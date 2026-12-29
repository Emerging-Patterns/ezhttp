# proofs of laws/CookieDomainLowercased.bend
import Base
import ../src/cookie.bend as Cookie
import ../laws/CookieDomainLowercased.bend as Laws

def Laws.cookie_named_domain(c, h, t, e):
  %e : {Cookie.cookie.domain.dot(c, _, h, t)
    == Cookie.cookie.domain(c, String.to_lower(SCon{h, t})) : Cookie.Cookie}
  {==}

def Laws.cookie_named_domain_dot(_c, _h, _t):
  {==}

def Laws.cookie_named_domain_empty(_c):
  {==}

def Laws.cookie_named_domain_dot_alone(_n, _v, _x, _m, _d, _p, _s, _h, _ss, _ho):
  {==}

def Laws.cookie_domain_sets(_n, _v, _x, _m, _d, _p, _s, _h, _ss, _ho, _host):
  {==}
