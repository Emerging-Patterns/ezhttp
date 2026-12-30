# A server does not decode again a part of a request's head or body whose
# octets are all ASCII: they are their own text. What it hands on is what
# decoding every part says (laws/HandlerGetsRequestText.bend), for every
# request and whatever its octets are, those that are no UTF-8 among them.
import Base
import ../src/http.bend as Http
import ../src/step.bend as Step
import ../src/qs.bend as Qs

# LAW: the text of any octets
law text:
  for +o: String
  {Qs.octets.text.quick(o) == Qs.octets.text(o) : String}

# LAW: the text of any header fields
law headers:
  for hs: List<&2, Http.Header>
  {Qs.octets.headers.quick(hs) == Qs.octets.headers(hs)
    : List<&2, Http.Header>}

# LAW: the request as text
law request:
  for req: Http.Request
  {Step.step.text.quick(req) == Step.step.text(req) : Http.Request}
