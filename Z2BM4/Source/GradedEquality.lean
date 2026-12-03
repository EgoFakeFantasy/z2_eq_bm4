import Z2BM4.Source.Extensionality
import Z2BM4.Source.Foundation.Logic.FirstOrder.Metatheory.Quantifier.Closure

namespace Item1GradedEquality

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

variable {σ : Signature.{0,0,0}} {N S : σ.SortSymbol}

variable (L : Item1Extensionality.Language σ N S)

variable {B F : SortContext σ}

/-- Object-language pointwise set equality. Both terms are weakened
under a fresh number binder, leaving their old variables in scope. -/
def pointEq (u v : Term σ B F S) : Formula σ B F :=
  .forallE N (.iff (L.atom (.bvar .here) (u.weakenBound N))
    (L.atom (.bvar .here) (v.weakenBound N)))

def translate [DecidableEq σ.SortSymbol] : {B F : SortContext σ} → Formula σ B F → Formula σ B F
  | _, _, .truth => .truth
  | _, _, .falsum => .falsum
  | _, _, .rel r ts => .rel r ts
  | _, _, @Formula.equal _ _ _ s t u =>
    if h : s = S then pointEq L (h ▸ t) (h ▸ u) else .equal t u
  | _, _, .imp a b => .imp (translate a) (translate b)
  | _, _, .conj a b => .conj (translate a) (translate b)
  | _, _, .disj a b => .disj (translate a) (translate b)
  | _, _, .iff a b => .iff (translate a) (translate b)
  | _, _, .neg a => .neg (translate a)
  | _, _, .forallE s a => .forallE s (translate a)
  | _, _, .existsE s a => .existsE s (translate a)

private theorem translateSet [DecidableEq σ.SortSymbol] (t u : Term σ B F S) :
    translate L (.equal t u) = pointEq L t u := by simp [translate]

private theorem argsCast {B' F' i j : SortContext σ} (h : i = j) (ts : Arguments σ B F i)
    (b : VariableSubstitution σ B B' F') (f : VariableSubstitution σ F B' F') :
    (h ▸ ts : Arguments σ B F j).substituteMapped b f = h ▸ ts.substituteMapped b f := by cases h; rfl

private theorem pointMapped {B' F' : SortContext σ} (t u : Term σ B F S)
    (b : VariableSubstitution σ B B' F') (f : VariableSubstitution σ F B' F') :
    (pointEq L t u).substituteMapped b f =
      pointEq L (t.substituteMapped b f) (u.substituteMapped b f) := by
  simp [pointEq, Item1Comprehension.Membership.atom, Formula.substituteMapped, argsCast,
    Arguments.substituteMapped, Term.substituteMapped, VariableSubstitution.liftBound]

private theorem translateMapped [DecidableEq σ.SortSymbol] {B' F' : SortContext σ}
    (p : Formula σ B F) (b : VariableSubstitution σ B B' F') (f : VariableSubstitution σ F B' F') :
    translate L (p.substituteMapped b f) = (translate L p).substituteMapped b f := by
  induction p generalizing B' F' with
  | @equal B F s t u =>
    by_cases h : s = S
    · subst s
      change translate L (.equal _ _) = (translate L (.equal t u)).substituteMapped b f
      rw [translateSet, translateSet, pointMapped]
    · simp [translate, h, Formula.substituteMapped]
  | _ => simp_all [translate, Formula.substituteMapped]

/-- Translation commutes with capture-avoiding simultaneous substitution. -/
theorem translateSub [DecidableEq σ.SortSymbol] {B' F' : SortContext σ}
    (p : Formula σ B F) (s : Substitution σ B F B' F') :
    translate L (p.substitute s) = (translate L p).substitute s := by
  cases s with
  | id => rfl
  | map b f => exact translateMapped L p b f

variable [DecidableEq σ.SortSymbol]

private theorem generalizeTop {s} (p : OpenFormula σ (s :: F)) :
    translate L (p.forallFreeTop s) = (translate L p).forallFreeTop s :=
  congrArg (Formula.forallE s) (translateSub L p Substitution.abstractFreeTop)

/-- A comprehension leaf keeps the same shape with the translated body,
including the original binding of all free parameters. -/
theorem comprehension (p : OpenFormula σ (N :: F)) :
    translate L (Item1Comprehension.comprehension L.toMembership p) =
      Item1Comprehension.comprehension L.toMembership (translate L p) := by
  unfold Item1Comprehension.comprehension
  apply congrArg (Formula.existsE S)
  apply congrArg (Formula.forallE N)
  apply congrArg (Formula.iff _)
  exact translateSub L p _

theorem translateClose (p : OpenFormula σ F) : translate L (Metatheory.Formula.forall_close p) =
    Metatheory.Formula.forall_close (translate L p) := by
  induction F with
  | nil => rfl
  | cons s F ih =>
    simp only [Metatheory.Formula.forall_close_cons,← generalizeTop,ih]

end Item1GradedEquality
