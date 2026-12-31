# Heads and chunked bodies that ended a JavaScript server, and heads at the
# sizes it takes, sent to one serving on 127.0.0.1:3000. It must answer each with the status named
# and still be there for the next.
import socket
import sys
import time

END = b"Host: h\r\nConnection: close\r\n"


def rep(unit, n):
    return (unit * (n // len(unit) + 1))[:n]


def target(prefix, unit, line=4096):
    n = line - len(b"GET " + prefix + b" HTTP/1.1")
    return b"GET " + prefix + rep(unit, n)


def filled(start, head=8190):
    base = start + b" HTTP/1.1\r\n" + END + b"X-Pad: "
    return base + b"a" * (head - len(base) - 4) + b"\r\n\r\n"


def fields(name, unit, head):
    base = b"GET /x HTTP/1.1\r\n" + END + name
    return base + rep(unit, head - len(base) - 4) + b"\r\n\r\n"


# a head that is refused, and a long body nothing reads: the method of such a
# request was read by splitting all of it into lines
def refused(line, name):
    return line + b"\r\n" + END + name + b"\r\n\r\n" + b"z" * 100000


def chunked(chunks):
    head = b"POST /c HTTP/1.1\r\n" + END + b"Transfer-Encoding: chunked\r\n\r\n"
    return head + chunks + b"0\r\n\r\n"


CASES = [
    ("a coding that is not chunked",
     refused(b"POST /c HTTP/1.1", b"Transfer-Encoding: gzip"), 400),
    ("a length that is no number",
     refused(b"POST /c HTTP/1.1", b"Content-Length: x"), 400),
    ("a length and a coding", refused(
        b"POST /c HTTP/1.1",
        b"Content-Length: 3\r\nTransfer-Encoding: chunked"), 400),
    ("a HEAD refused", refused(b"HEAD /c HTTP/1.1", b"Content-Length: x"),
     400),
    ("blank lines first",
     b"\r\n" * 50000 + b"GET /x HTTP/1.1\r\n" + END + b"\r\n", 400),
    ("very many chunks", chunked(b"1\r\nx\r\n" * 10000), 200),
    ("a long chunk extension", chunked(b"1;" + b"a" * 60000 + b"\r\nx\r\n"), 200),
    ("a long segment", filled(target(b"/", b"a")), 200),
    ("escapes in the path", filled(target(b"/", b"%41")), 200),
    ("escapes in the query", filled(target(b"/x?q=", b"%C3%A9")), 200),
    ("a field", fields(b"X: ", b"a", 8192), 200),
    ("a cookie", fields(b"Cookie: ", b";=", 8192), 200),
    ("a list", fields(b"Connection: close\r\nVary: ", b"a,", 8192), 200),
    ("a long line", filled(target(b"/", b"a", 4097)), 414),
    ("a long head", fields(b"X: ", b"a", 8193), 431),
    ("a head that killed it", fields(b"X: ", b"a", 40000), 431),
    ("a line that killed it", filled(target(b"/", b"a", 30000), 30100), 431),
    ("a head over 65536", fields(b"X: ", b"a", 70000), 431),
    ("a head with no end", b"GET /x HTTP/1.1\r\nX: " + b"a" * 100000, 431),
]


def connect():
    for _ in range(200):
        try:
            return socket.create_connection(("127.0.0.1", 3000), timeout=30)
        except OSError:
            time.sleep(0.1)
    sys.exit("no server")


def ask(data, step):
    s = connect()
    got = b""
    try:
        for i in range(0, len(data), step):
            s.sendall(data[i:i + step])
            if step < len(data):
                time.sleep(0.002)
    except OSError:
        pass
    try:
        while True:
            x = s.recv(65536)
            if not x:
                break
            got += x
    except OSError:
        pass
    s.close()
    return got[9:12].decode("latin1")


# a body of 60,000 octets that arrives an octet at a time, in as many pieces
def drip():
    s = connect()
    s.setsockopt(socket.IPPROTO_TCP, socket.TCP_NODELAY, 1)
    got = b""
    try:
        s.sendall(b"POST /d HTTP/1.1\r\n" + END + b"Content-Length: 60000\r\n\r\n")
        for _ in range(60000):
            s.send(b"x")
            t = time.perf_counter()
            while time.perf_counter() - t < 0.0001:
                pass
        got = s.recv(65536)
    except OSError:
        pass
    s.close()
    return got[9:12].decode("latin1")


# many requests sent at once on one connection: each costs the same however
# many wait behind it, so all are answered soon (they took minutes when each
# read all that was waiting)
def pipeline():
    one = b"GET /x HTTP/1.1\r\nHost: h\r\n\r\n"
    n = (1 << 18) // len(one)
    s = connect()
    end = time.time() + 40
    got = 0
    tail = b""
    try:
        s.sendall(one * (n - 1) + b"GET /x HTTP/1.1\r\n" + END + b"\r\n")
        while time.time() < end:
            x = s.recv(65536)
            if not x:
                break
            y = tail + x
            got += y.count(b"HTTP/1.1 200") - tail.count(b"HTTP/1.1 200")
            tail = y[-11:]
    except OSError:
        pass
    s.close()
    return got, n


failed = 0
got, sent = pipeline()
if got != sent:
    print(f"requests on one connection: {got} of {sent} answered in 40 s")
    failed += 1
status = drip()
if status != "200":
    print(f"a body an octet at a time: {status!r}, not '200'")
    failed += 1
for name, data, want in CASES:
    for step in (len(data), 1000):
        status = ask(data, step)
        if status != str(want):
            print(f"{name}, {len(data)} octets in {step}s: {status!r}, not {want}")
            failed += 1
if ask(filled(b"GET /last"), 1 << 20) != "200":
    print("the server is gone")
    failed += 1
sys.exit(1 if failed else 0)
