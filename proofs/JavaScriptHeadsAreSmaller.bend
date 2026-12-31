# proofs of laws/JavaScriptHeadsAreSmaller.bend
import Base
import ../src/step.bend as Step
import ../laws/JavaScriptHeadsAreSmaller.bend as Laws

def Laws.wide_refuses_none(_head, _line):
  {==}

def Laws.head_over(head, line, over):
  %over : {Step.step.narrow.sizes(_, line) == Some{431} : Maybe<&2, U32>}
  {==}

def Laws.line_over(head, line, fits, over):
  %fits : {Step.step.narrow.sizes(_, line) == Some{414} : Maybe<&2, U32>}
  %over : {Step.step.narrow.line(_) == Some{414} : Maybe<&2, U32>}
  {==}

def Laws.within(head, line, fits, short):
  %fits : {Step.step.narrow.sizes(_, line) == None{} : Maybe<&2, U32>}
  %short : {Step.step.narrow.line(_) == None{} : Maybe<&2, U32>}
  {==}
