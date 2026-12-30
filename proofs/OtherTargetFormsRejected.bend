# proofs of laws/OtherTargetFormsRejected.bend
import Base
import ../src/http.bend as Http
import ../laws/OtherTargetFormsRejected.bend as Laws

def Laws.ask_rejects_other_forms(method, target, ls, body, es, ea, eh, et):
  %es : {Http.ask.origin(method, target, ls, body,
    Http.target.form(method, target, _))
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
  %ea : {Http.ask.origin(method, target, ls, body,
    Http.target.other(method, _, target))
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
  %eh : {Http.ask.origin(method, target, ls, body,
    Http.target.some(Http.target.parts(Http.target.scheme(_,
      _u => Http.target.after("https://", target)))))
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
  %et : {Http.ask.origin(method, target, ls, body,
    Http.target.some(Http.target.parts(_)))
    == Http.Bad{"the request-target is not in origin-form"} : Http.Request}
  {==}
