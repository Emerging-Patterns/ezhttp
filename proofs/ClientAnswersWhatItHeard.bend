# proofs of laws/ClientAnswersWhatItHeard.bend
import Base
import ../laws/ClientAnswersWhatItHeard.bend as Laws
import ../laws/TimeoutsReadAsTimedOut.bend as Late
import ./TimeoutsReadAsTimedOut.bend as _Late

def Laws.answer_heard(_status, _headers, _reason, _keep, _body):
  {==}

def Laws.body_decoded(_body):
  {==}

def Laws.answer_torn(_why):
  {==}

def Laws.timed_out_late(why):
  Late.why_late_timed_out(why)

def Laws.timed_out_heard(_status, _headers, _reason, _body):
  {==}

def Laws.hop_heard(_left, _url, _status, _headers, _reason, _body):
  {==}

def Laws.hop_failed(_left, _url, _why):
  {==}
