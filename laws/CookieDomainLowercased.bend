# For every cookie and Domain attribute value, the attribute (named
# `domain` once lowercased) stores the value lowercased, without the one `.` it
# may start with, as the cookie's domain and clears host-only (RFC 6265
# §5.2.3), leaving every other field as it was. So `.example.com` is
# `example.com`, which its subdomains match
# (laws/CookieDomainMatchesDotSuffix.bend). An empty value is ignored, and a `.`
# alone leaves no domain, so the cookie is host-only (§5.3 step 6).
import Base
import ../src/cookie.bend as Cookie

# LAW (RFC 6265 §5.2.3): Domain is stored lowercase
law cookie_named_domain:
  for c: Cookie.Cookie
  for +h: Char
  for +t: String
  for e: {False{} == Char.is_eq(h, '.') : Bool}
  {Cookie.cookie.named(c, "domain", SCon{h, t})
    == Cookie.cookie.domain(c, String.to_lower(SCon{h, t})) : Cookie.Cookie}

# LAW (§5.2.3): a leading dot is dropped
law cookie_named_domain_dot:
  for c: Cookie.Cookie
  for +h: Char
  for +t: String
  {Cookie.cookie.named(c, "domain", SCon{'.', SCon{h, t}})
    == Cookie.cookie.domain(c, String.to_lower(SCon{h, t})) : Cookie.Cookie}

# LAW (§5.2.3): an empty Domain is ignored
law cookie_named_domain_empty:
  for +c: Cookie.Cookie
  {Cookie.cookie.named(c, "domain", "") == c : Cookie.Cookie}

# LAW (§5.2.3, §5.3 step 6): a dot alone is no domain, so the cookie goes back
# to the host that set it only
law cookie_named_domain_dot_alone:
  for +name: String
  for +value: String
  for +expires: String
  for +max_age: String
  for +domain: String
  for +path: String
  for +secure: Bool
  for +http_only: Bool
  for +same_site: String
  for +host_only: Bool
  {Cookie.cookie.named(Cookie.Cookie{name, value, expires, max_age, domain,
    path, secure, http_only, same_site, host_only}, "domain", ".")
    == Cookie.Cookie{name, value, expires, max_age, "", path, secure, http_only,
      same_site, True{}} : Cookie.Cookie}

# LAW (§5.3 step 6): a Domain attribute clears host-only
law cookie_domain_sets:
  for +name: String
  for +value: String
  for +expires: String
  for +max_age: String
  for +domain: String
  for +path: String
  for +secure: Bool
  for +http_only: Bool
  for +same_site: String
  for +host_only: Bool
  for host: String
  {Cookie.cookie.domain(Cookie.Cookie{name, value, expires, max_age, domain, path, secure,
    http_only, same_site, host_only}, host)
    == Cookie.Cookie{name, value, expires, max_age, host, path, secure,
      http_only, same_site, False{}} : Cookie.Cookie}
