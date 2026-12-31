# Reply heads that ended a JavaScript program that fetches them, and one at the
# size it takes, given by one server to the client built on JavaScript.
import socket
import subprocess
import threading

END = b"Content-Length: 2\r\nConnection: close\r\n\r\nok"
OK = b"HTTP/1.1 200 OK\r\n"
OVER = "failed the response head is over 8192 octets"


def head(size):
    pad = size - len(OK) - len(b"X: \r\nContent-Length: 2\r\nConnection: close")
    return OK + b"X: " + b"a" * pad + b"\r\n" + END


CASES = [
    ("a head of 8192", head(8192), "status 200"),
    ("a head of 8193", head(8193), OVER),
    ("a line that killed it", OK + b"a" * 30000 + b"\r\n" + END, OVER),
    ("lines that killed it", OK + b"a:\r\n" * 20000 + END, OVER),
    ("a head with no end", OK + b"a:\r\n" * 20000, OVER),
    ("very many chunks", OK + b"Transfer-Encoding: chunked\r\n\r\n"
     + b"1\r\nx\r\n" * 100000 + b"0\r\n\r\n", "status 200"),
]

listener = socket.create_server(("127.0.0.1", 18872))
reply = [b""]


def serve():
    while True:
        s = listener.accept()[0]
        try:
            s.recv(65536)
            s.sendall(reply[0])
        except OSError:
            pass
        s.close()


threading.Thread(target=serve, daemon=True).start()
failed = 0
for name, data, want in CASES:
    reply[0] = data
    run = subprocess.run(["bun", "client.js"], capture_output=True, timeout=120)
    said = run.stdout.decode("latin1") + run.stderr.decode("latin1")[:300]
    if not said.startswith(want):
        print(f"{name}: {said!r}, not {want!r}")
        failed += 1
raise SystemExit(1 if failed else 0)
