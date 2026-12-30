# A blank line before a request is passed over: some clients send one after a
# body, where the server looks for the next request (RFC 9112 §2.2). A text
# with one before it is heard as the text is without it: the same request, or
# the same reason it is bad, and the same octets left for the request after
# it. That is one blank line, as CRLF; a request after two is refused.
#
# also rests on: laws/RequestReadUntilWhole.bend (the server stops receiving
# such a request where it ends)
import Base
import ../src/step.bend as Step

# LAW (RFC 9112 §2.2): a blank line before a request changes nothing
law blank_passed:
  for +raw: String
  for +e: {String.starts_with(raw, "\r\n") == False{} : Bool}
  {Step.step.asked("\r\n" ++ raw) == Step.step.asked(raw) : Step.Heard}

# LAW: and one that has two before it is refused
law two_refused:
  for +raw: String
  {Step.step.asked("\r\n\r\n" ++ raw) == Step.step.asked("\r\n\r\n")
    : Step.Heard}
