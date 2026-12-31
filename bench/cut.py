# A reply that ends its connection arrives whole, though the client sends more
# while it is written, and the wait for that client is bounded. Takes the
# command that serves (server.bend of the flake check), native or JavaScript.
import signal
import socket
import subprocess
import sys
import threading
import time

SERVER = sys.argv[1:]
WHOLE = 4000000
failed = []


def check(name, ok, seen):
    print(f"{'ok  ' if ok else 'FAIL'} {name}: {seen}")
    if not ok:
        failed.append(name)


def connect(window=65536):
    sock = socket.socket()
    sock.setsockopt(socket.SOL_SOCKET, socket.SO_RCVBUF, window)
    sock.settimeout(20)
    sock.connect(("127.0.0.1", 3000))
    return sock


def start(*args):
    server = subprocess.Popen(SERVER + list(args), stdout=subprocess.PIPE,
                              stderr=subprocess.PIPE)
    for _ in range(600):
        try:
            with socket.create_connection(("127.0.0.1", 3000), 1) as probe:
                if args[0] != "limit":
                    return server
                # a probe of a serve with a limit would be one of them
        except OSError:
            time.sleep(0.05)
    server.kill()
    sys.exit("no server")


def start_limit(count):
    server = subprocess.Popen(SERVER + ["limit", str(count)],
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    time.sleep(1.5)
    assert server.poll() is None, "no server"
    return server


def stop(server):
    server.kill()
    server.communicate()


def request(path=b"/big", version=b"1.1", fields=b"", body=b""):
    method = b"POST " if body else b"GET "
    if body:
        fields += b"Content-Length: %d\r\n" % len(body)
    return (method + path + b" HTTP/" + version + b"\r\nHost: a\r\n" + fields
            + b"\r\n" + body)


CLOSE = b"Connection: close\r\n"


def read(sock, pause=0.001):
    """The octets of the body that came, and how the connection ended."""
    got = bytearray()
    try:
        while True:
            data = sock.recv(65536)
            if not data:
                how = "end"
                break
            got += data
            time.sleep(pause)
    except OSError as error:
        how = type(error).__name__
    _, _, body = bytes(got).partition(b"\r\n\r\n")
    return len(body), how


def whole(name, first, more, after=0.5):
    """`first` is sent, `more` while its reply is on the way."""
    sock = connect()
    sock.sendall(first)
    time.sleep(after)
    for part in more:
        sock.sendall(part)
        time.sleep(0.05)
    seen = read(sock)
    check(name, seen == (WHOLE, "end"), seen)
    sock.close()


def replies():
    server = start("serve", "0", "60000")
    whole("Connection: close, then another request",
          request(fields=CLOSE), [request()])
    whole("a body that goes on arriving",
          request(fields=CLOSE, body=b"abcd"), [b"x" * 100] * 10)
    whole("HTTP/1.0, then more", request(version=b"1.0"), [request()])
    stop(server)
    server = start("serve", "1", "60000")
    whole("max 1, two requests in turn", request(), [request()])
    stop(server)
    server = start_limit(1)
    whole("the last connection of a limit", request(), [request()])
    stop(server)


def refused_late():
    """A 408 is read after the client has sent what was late."""
    server = start("serve", "0", "500")
    sock = connect()
    sock.sendall(b"GET / HTTP/1.1\r\n")
    time.sleep(0.8)
    got = b""
    try:
        for _ in range(3):
            sock.sendall(b"Host: a\r\n")
            time.sleep(0.05)
    except OSError:
        pass
    try:
        while True:
            data = sock.recv(4096)
            if not data:
                break
            got += data
        how = "end"
    except OSError as error:
        how = type(error).__name__
    check("a 408, then the rest of the request",
          got.startswith(b"HTTP/1.1 408") and how == "end", (got[:12], how))
    sock.close()
    stop(server)


def small():
    """A short reply is as much at risk when the server chose to end the
    connection, or octets of the client's wait."""
    server = start("serve", "1", "60000")
    sock = connect()
    sock.sendall(request(b"/"))
    time.sleep(0.3)
    try:
        sock.sendall(request(b"/"))
    except OSError:
        pass
    time.sleep(0.3)
    seen = read(sock, 0)
    check("max 1, a second request before the reply is read",
          seen == (2, "end"), seen)
    stop(server)
    server = start("serve", "0", "60000")
    sock = connect()
    sock.sendall(request(b"/", fields=CLOSE) + b"x" * 200000)
    time.sleep(0.3)
    seen = read(sock, 0)
    check("Connection: close with more behind it than was read",
          seen == (2, "end"), seen)
    stop(server)


def held(name, fields, sends, most, least=0):
    """With max 1, how long the next client waits behind one that was answered
    with Connection: close and does not close."""
    server = start("serve", "1", "60000")
    first = connect()
    first.sendall(request(b"/", fields=fields))
    done = threading.Event()

    def flood():
        try:
            while not done.is_set():
                first.sendall(b"x" * sends)
                time.sleep(0.01)
        except OSError:
            pass

    if sends:
        threading.Thread(target=flood, daemon=True).start()
    time.sleep(0.2)
    since = time.monotonic()
    second = connect()
    second.sendall(request(b"/", fields=CLOSE))
    answer = second.recv(4096)
    took = round(time.monotonic() - since, 2)
    done.set()
    check(name, answer.startswith(b"HTTP/1.1 200") and least <= took < most,
          took)
    stop(server)


def stopped():
    """A stop does not wait for a client that will not close longer than the
    linger does."""
    server = start("serve", "1", "60000")
    sock = connect()
    sock.sendall(request(b"/"))
    time.sleep(0.2)
    since = time.monotonic()
    server.send_signal(signal.SIGTERM)
    server.wait(20)
    took = round(time.monotonic() - since, 2)
    check("a stop with a client that will not close", took < 2, took)


def seen_end():
    """The client is told the reply is over at once, not after the wait."""
    server = start("serve", "0", "60000")
    sock = connect()
    since = time.monotonic()
    sock.sendall(request(b"/", fields=CLOSE))
    seen = read(sock, 0)
    took = round(time.monotonic() - since, 3)
    check("the end comes with the reply", seen == (2, "end") and took < 0.5,
          (seen, took))
    stop(server)


replies()
refused_late()
small()
seen_end()
held("one that asked to close and will not is not waited for", CLOSE, 0, 0.4)
held("a client that says nothing more", b"", 0, 2, 0.5)
held("a client that sends without end", b"", 100, 6, 4)
if len(SERVER) == 1:
    stopped()
sys.exit(1 if failed else 0)
