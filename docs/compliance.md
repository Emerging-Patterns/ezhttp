# ezhttp compliance

Each guarantee is one file under [laws/](../laws/), proved by the file of the same name under [proofs/](../proofs/); `LAWS.bend` and `PROOF.bend` import them (`bend PROOF.bend` prints `ALL PROOFS CHECK`). What `ezhttp` trusts rather than proves is documented inline where assumed.

## Standards targeted

- **RFC 3986 (URI):** lowercased scheme (§3.1), `//` authority (§3), userinfo stripped (§3.2.1), IPv4 and bracketed IPv6 hosts (§3.2.2), explicit ports `0..65535` or scheme defaults 80/443 (§3.2.3), absolute path with trailing slash preserved (§3.3), query preserved and fragment dropped (§3.4–3.5), percent-encoding per §2.1/§2.3 and UTF-8 bytes (RFC 3629).
- **RFC 2818 (HTTP over TLS):** `https` selects TLS and port 443 (handshake via `bend-kit-wire`).
- **RFC 9110 (HTTP Semantics):** case-insensitive field names (§5.1), refusal of requests with a header line whose name is no token (§5.6.2) or has no colon right after it, OWS trimmed (§5.5), `Host` on every HTTP/1.1 client request (§7.2), exact octet `Content-Length` (§8.6), safe/idempotent methods (§9.2–9.3), standard reason phrases (§15), empty bodies for HEAD/204/304, `100 Continue` for a client that expects it (§10.1.1), `408` for late requests (§15.5.9), `431` for a head over 64 KiB (RFC 6585 §5), `413` for a body over the limit a server sets (§15.5.14; none by default).
- **RFC 9112 (HTTP/1.1 Syntax & Routing):** CRLF framing (§2.1), a blank line before a request passed over (§2.2), a request line of a method, a target and an `HTTP/1.x` version with one space between them (§2.3, §3), origin-form and `OPTIONS *` (§3.2), strict `Content-Length` / `Transfer-Encoding` conflict & smuggling rejection (§6.3), rejection of whitespace before header colons, obs-fold, bare CR, NUL, and missing/duplicate `Host` on server requests, chunked transfer decoding (§7.1), refusal of requests with any other transfer coding (§6.1), torn-body detection (§8), interim `1xx` skipping on client, persistent connections and pipelined requests on server (§9.3).
- **RFC 7578 (multipart/form-data):** boundary framing, `Content-Disposition` escaping (`"`, CR, LF), refusal of colliding boundaries.
- **RFC 4648 / 7617 / 6750 (Auth):** Base64 Basic auth and Bearer token formatting.
- **RFC 6265 (Cookies):** `Set-Cookie` parsing/serialization, domain/path matching, `Cookie` header joining, `Max-Age` expiry semantics.
- **RFC 9111 (Caching):** `Cache-Control` (`no-store`, `no-cache`, `max-age`, `public`, `private`) and freshness checks.
- **Fetch CORS protocol:** simple requests and `OPTIONS` preflight; refused origins/methods/headers return `400`; credentials never pair with `*`.

## Not claimed

HTTP/2 (RFC 9113), HTTP/3 (RFC 9114), server-side TLS, server-side multipart parsing, pipelining on client, trailers, an expectation other than `100-continue`, shared caching or IMF-fixdate arithmetic, full browser cookie jar eviction/PSL, `allow_origin_regex`, IPv6 zone IDs, absolute-form request targets, and obs-fold unfolding.
