# A server told to stop, as laws/StopsAreBounded.bend's trusted half has it:
# the effects of src/stop.c and what src/server.bend does with their answers.
# Takes the server (native), the same built to take at most 2 connections after
# a signal, then the command that serves it from JavaScript.
# Times are bounds a slow machine keeps; each case is a second or a few.
import signal
import socket
import subprocess
import sys
import threading
import time

NATIVE, FEW, JS = sys.argv[1], sys.argv[2], sys.argv[3:]
HEAD = (b"POST / HTTP/1.1\r\nHost: a\r\nContent-Type: text/plain\r\n"
        b"Content-Length: 4\r\n\r\n")
failed = []


def check(name, ok, seen):
    if not ok:
        print(f"{name}: {seen}")
        failed.append(name)


def connect(port=3000):
    return socket.create_connection(("127.0.0.1", port), timeout=30)


def start(*args, ports=(3000,), command=None):
    server = subprocess.Popen((command or [NATIVE]) + list(args),
                              stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    for port in ports:
        for _ in range(600):
            try:
                connect(port).close()
                break
            except OSError:
                time.sleep(0.05)
        else:
            server.kill()
            sys.exit("no server")
    return server


def end(server):
    """The status it ended with, the seconds that took, and what it wrote."""
    since = time.monotonic()
    try:
        out, err = server.communicate(timeout=30)
    except subprocess.TimeoutExpired:
        server.kill()
        out, err = server.communicate()
    took = time.monotonic() - since
    return server.returncode, round(took, 2), out.decode(), err.decode()


def stop(server, sig=signal.SIGTERM):
    server.send_signal(sig)
    return end(server)


def get(sock, path=b"/"):
    sock.sendall(b"GET " + path + b" HTTP/1.1\r\nHost: a\r\n\r\n")


def reply(sock):
    """A whole reply, or None when the connection ends before one."""
    got = b""
    try:
        while True:
            head, mark, body = got.partition(b"\r\n\r\n")
            if mark:
                for line in head.lower().split(b"\r\n"):
                    name, _, value = line.partition(b":")
                    if name == b"content-length" and len(body) >= int(value):
                        return got
            more = sock.recv(65536)
            if not more:
                return None
            got += more
    except OSError:
        return None


def says_close(answer):
    return answer is not None and b"connection: close" in answer.lower()


def idle():
    for sig in (signal.SIGTERM, signal.SIGINT):
        status, took, out, _ = stop(start(), sig)
        check(f"an idle server, {sig.name}",
              status == 0 and took < 5 and out == "returned 3000\n",
              (status, took, out))


def just_started():
    """The signal is caught before the port is open: whoever has connected is
    answered, however early the signal."""
    ends = []
    for _ in range(20):
        server = subprocess.Popen([NATIVE], stdout=subprocess.PIPE,
                                  stderr=subprocess.PIPE)
        since = time.monotonic()
        while time.monotonic() - since < 30:
            try:
                sock = connect()
                break
            except OSError:
                pass
        else:
            server.kill()
            sys.exit("no server")
        server.send_signal(signal.SIGTERM)
        sock.close()
        ends.append(end(server)[0])
    check("a server just started", ends == [0] * 20, ends)


def kept_alive():
    server = start()
    sock = connect()
    get(sock)
    first = reply(sock)
    status, took, _, _ = stop(server)
    check("a kept-alive connection, idle",
          first is not None and status == 0 and took < 5 and reply(sock) is None,
          (status, took, first))


def half_a_request():
    server = start()
    sock = connect()
    sock.sendall(HEAD)
    time.sleep(0.5)
    server.send_signal(signal.SIGTERM)
    time.sleep(0.5)
    sock.sendall(b"body")
    answer = reply(sock)
    status, took, _, _ = end(server)
    check("a request half sent", says_close(answer) and status == 0,
          (status, took, answer))


def stuck_handler():
    server = start("short")
    sock = connect()
    get(sock, b"/stuck")
    time.sleep(0.5)
    status, took, _, err = stop(server)
    check("a stuck handler, a limit of 2 s",
          status == 0 and 2 < took < 8 and "not stopped in time" in err,
          (status, took, err))


def term_twice():
    server = start()
    sock = connect()
    get(sock, b"/long")
    time.sleep(0.5)
    server.send_signal(signal.SIGTERM)
    time.sleep(0.5)
    alive = server.poll() is None
    status, took, _, _ = stop(server)
    check("TERM, then TERM", alive and status == 128 + signal.SIGTERM and took < 5,
          (alive, status, took))


def two_serves():
    server = start("two", ports=(3000, 3001))
    socks = [connect(3000), connect(3001)]
    for sock in socks:
        get(sock, b"/short")
    time.sleep(0.3)
    server.send_signal(signal.SIGTERM)
    answers = [reply(sock) for sock in socks]
    status, took, out, _ = end(server)
    check("two serves",
          status == 0 and all(map(says_close, answers))
          and sorted(out.split("\n")[:2]) == ["returned 3000", "returned 3001"],
          (status, took, out, answers))


def turned_off():
    status, took, out, _ = stop(start("off"))
    check("stop.within(0)", status == -signal.SIGTERM and out == "",
          (status, took, out))


def client(slow, seen, lock, signalled, done):
    """Requests, one after another, on a connection kept while the server lets
    it. A request with no reply is counted as lost, except one sent more than
    50 ms after the signal on a kept connection, which may meet the end of the
    100 ms a waiting connection gets."""
    sock = None
    while not done.is_set():
        fresh = sock is None
        try:
            if fresh:
                sock = connect()
        except OSError:
            return
        sent = time.monotonic()
        try:
            if slow:
                sock.sendall(HEAD)
                time.sleep(0.03)
                sock.sendall(b"body")
            else:
                get(sock)
            answer = reply(sock)
        except OSError:
            answer = None
        if answer is None:
            late = signalled and sent > signalled[0] + 0.05
            with lock:
                if fresh:
                    seen["new"] += 1
                elif not late:
                    seen["kept"] += 1
            break
        if says_close(answer):
            sock.close()
            sock = None


def busy(run):
    server = start()
    seen, lock = {"new": 0, "kept": 0}, threading.Lock()
    signalled, done = [], threading.Event()
    threads = [threading.Thread(target=client,
                                args=(i % 2 == 0, seen, lock, signalled, done))
               for i in range(50)]
    for thread in threads:
        thread.start()
    time.sleep(1)
    signalled.append(time.monotonic())
    status, took, _, _ = stop(server)
    done.set()
    for thread in threads:
        thread.join(60)
    # What is promised: every request is answered but for those of the
    # connections that finish being set up in the instant the listener ends,
    # which are reset with nothing of theirs read. How many that is depends on
    # the machine; rarely more than 1 has been seen. A server that ends its
    # listener any later loses those that connect meanwhile, up to 34 of these
    # 50 when it was 1 ms later. A client refused is not counted, as it knows
    # that it sent nothing.
    check(f"50 busy clients, run {run}",
          status == 0 and seen["kept"] == 0 and seen["new"] <= 5,
          (status, took, seen))


def queued():
    """Connections that wait in the queue at the signal, as the one thread is
    busy: each is taken and answered, up to as many as a stop takes."""
    for command, answered in ((NATIVE, 5), (FEW, 2)):
        server = start(command=[command])
        first = connect()
        get(first, b"/busy")
        time.sleep(0.1)
        socks = [connect() for _ in range(5)]
        for sock in socks:
            get(sock)
        server.send_signal(signal.SIGTERM)
        answers = [reply(sock) is not None for sock in socks]
        status, took, _, _ = end(server)
        check(f"queued connections, {answered} taken",
              status == 0 and answers == [i < answered for i in range(5)],
              (status, took, answers))


def javascript():
    """A JavaScript build serves a kept connection, whose second request it
    reads with the receive of a waiting one, and a signal ends it at once."""
    server = start(command=JS)
    sock = connect()
    answers = []
    for _ in range(2):
        get(sock)
        answers.append(reply(sock))
    status, took, _, err = stop(server)
    check("a JavaScript build",
          all(answers) and status == -signal.SIGTERM, (status, answers, err))


for case in (idle, just_started, kept_alive, half_a_request, stuck_handler, term_twice,
             two_serves, turned_off, queued,
             javascript):
    case()
for run in range(10):
    busy(run)
sys.exit(1 if failed else 0)
