import Z2BM4.Source.OpenCommandSyntax

namespace Item1OpenCommandLeaves

open Item1OpenCommandSyntax

def identity (k : Nat) : Cmd :=
  .save2 (.jump1 1 0) (.jump1 (k+1) 0)

/-- K captures its first argument in the body returned to the second caller. -/
def weakening (k : Nat) : Cmd :=
  .save2 (.save2 (.jump1 1 2) (.jump1 2 0)) (.jump1 (k+1) 0)

/-- S first calls f(x), saves its result h, then calls g(x). The final
callback supplies the latter result to h with the original continuation. -/
def distribution (k : Nat) : Cmd :=
  .save2
    (.save2
      (.save2
        (.save1 (.save1 (.jump2 1 0 3) (.jump2 4 2 0)) (.jump2 5 1 0))
        (.jump1 2 0))
      (.jump1 2 0))
    (.jump1 (k+1) 0)

/-- The escape ignores its own result continuation and passes its input
to the captured outer continuation. The major premise receives this escape. -/
def classicalLaw (k : Nat) : Cmd :=
  .save2 (.save2 (.jump1 3 0) (.jump2 1 0 2)) (.jump1 (k+1) 0)

def falsumElim (k : Nat) : Cmd :=
  .save2 (.absurd 0) (.jump1 (k+1) 0)

def contradiction (k : Nat) : Cmd :=
  .save2 (.save2 (.save1 (.absurd 0) (.jump2 1 3 0)) (.jump1 2 0)) (.jump1 (k+1) 0)

def explosion (k : Nat) : Cmd :=
  .save2 (.save2 (.save1 (.absurd 0) (.jump2 3 1 0)) (.jump1 2 0)) (.jump1 (k+1) 0)

/-- Deliver a refutation of A to the negative branch. A later invocation
of this refutation passes its A to the positive branch and the saved caller. -/
def caseAnalysis (k : Nat) : Cmd :=
  .save2
    (.save2 (.save2 (.jump2 4 0 3) (.jump2 1 0 2)) (.jump1 2 0))
    (.jump1 (k+1) 0)

def andIntro (k : Nat) : Cmd :=
  .save2
    (.save2
      (.save2 (.save1 (.jump2 0 3 2) (.jump2 1 5 0)) (.jump1 2 0))
      (.jump1 2 0))
    (.jump1 (k+1) 0)

/-- The two projections differ only in the slot delivered from the handler
for the pair. At delivery it sees the second component at 0 and the first at 2. -/
private def projection (left : Bool) (k : Nat) : Cmd :=
  .save2
    (.save1 (.absurd 0)
      (.save2
        (.save2 (.jump1 6 (if left then 2 else 0)) (.jump1 2 0))
        (.jump2 2 0 1)))
    (.jump1 (k+1) 0)

def andLeft (k : Nat) := projection true k

def andRight (k : Nat) := projection false k

private def injection (left : Bool) (k : Nat) : Cmd :=
  .save2
    (.save2
      (.save2 (.jump2 (if left then 2 else 0) 4 1) (.jump1 2 0))
      (.jump1 2 0))
    (.jump1 (k+1) 0)

def orLeft (k : Nat) := injection true k

def orRight (k : Nat) := injection false k

/-- Both case handlers close over the same formal result continuation.
The chosen branch supplies its witness directly to the corresponding proof. -/
def orElim (k : Nat) : Cmd :=
  .save2
    (.save2
      (.save2
        (.save2 (.jump2 6 0 3)
          (.save2 (.jump2 5 0 4)
            (.save1 (.absurd 0)
              (.save1 (.jump2 0 2 1) (.jump2 4 3 0)))))
        (.jump1 2 0))
      (.jump1 2 0))
    (.jump1 (k+1) 0)

end Item1OpenCommandLeaves
