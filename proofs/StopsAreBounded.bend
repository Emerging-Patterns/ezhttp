# proofs of laws/StopsAreBounded.bend
import Base
import ../src/step.bend as Step
import ../laws/StopsAreBounded.bend as Laws

def Laws.ends_when_empty(s, limit, elapsed, open, e):
  %e : {Step.step.stop.act(s, limit, elapsed, _) == Step.Halted{} : Step.Halt}
  {==}

def Laws.waits_until_due(s, limit, elapsed, open, e, d):
  %e : {Step.step.stop.act(s, limit, elapsed, _)
    == Step.Waits{Step.step.stop.over(s, limit)} : Step.Halt}
  %d : {Step.step.stop.due(s, limit, _)
    == Step.Waits{Step.step.stop.over(s, limit)} : Step.Halt}
  {==}

def Laws.cuts_when_due(s, limit, elapsed, open, e, d):
  %e : {Step.step.stop.act(s, limit, elapsed, _)
    == Step.step.stop.cuts(s) : Step.Halt}
  %d : {Step.step.stop.due(s, limit, _) == Step.step.stop.cuts(s) : Step.Halt}
  {==}

def Laws.second_cuts_all(limit):
  {==}

def Laws.third_ends(limit):
  {==}

def Laws.grace(limit, e):
  %e : {(Step.CutsIdle{}, (Step.Waiting{}, Step.step.stop.within(100, limit, _)))
    == (Step.CutsIdle{}, (Step.Waiting{}, 100)) : Step.Halt & Step.Stage & U32}
  {==}

def Laws.grace_within_limit(limit, e):
  %e : {Step.step.stop.within(100, limit, _) == limit : U32}
  {==}

def Laws.unasked_as_before(full):
  {==}
