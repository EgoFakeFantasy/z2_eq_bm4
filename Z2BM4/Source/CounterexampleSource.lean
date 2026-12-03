import Z2BM4.Source.ArithmeticRoot
import Z2BM4.Source.Comprehension

namespace Item1CounterexampleSource

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1ChallengeCompiler Item1ArithmeticRoot

variable {σ : Signature.{0,0,0}} {N S : σ.SortSymbol}

variable (mem : Item1Comprehension.Membership σ N S) (φ : OpenFormula σ [N,N])

def sentence : Sentence σ :=
  let member : Formula σ [N,S] [] := mem.atom (.bvar .here) (.bvar (.there .here))
  let earlier : Formula σ [N,N,S] [] := mem.atom (.bvar .here) (.bvar (.there (.there .here)))
  .forallE S (.imp (.existsE N member) (.neg (.forallE N (.imp member
    (.existsE N (.conj (φ.substitute Order.underQuantifiers) earlier))))))

/-- The literal minimum-principle conclusion, with minimality stated by
exclusion of every predecessor from the set. -/
def minimumSentence : Sentence σ :=
  let member : Formula σ [N,S] [] := mem.atom (.bvar .here) (.bvar (.there .here))
  let earlier : Formula σ [N,N,S] [] := mem.atom (.bvar .here) (.bvar (.there (.there .here)))
  .forallE S (.imp (.existsE N member) (.existsE N (.conj member
    (.forallE N (.imp (φ.substitute Order.underQuantifiers) (.neg earlier))))))

variable (M : Structure.{0,0,0,0} σ)

private theorem evalCast {B F d e : SortContext σ} (η : Hilbert.Assignment M B F)
    (eq : d = e) (args : Arguments σ B F d) :
    (eq ▸ args : Arguments σ B F e).eval η = eq ▸ args.eval η := by cases eq; rfl

def belongs (x : M.Carrier N) (p : M.Carrier S) : Prop :=
  M.relInterp mem.rel (mem.arity.symm ▸ Values.cons x (.cons p .nil))

private theorem atomHolds {B F : SortContext σ} (η : Hilbert.Assignment M B F)
    (x : Term σ B F N) (p : Term σ B F S) :
    (mem.atom x p).satisfies η ↔ belongs mem M (x.eval η) (p.eval η) := by
  change M.relInterp mem.rel ((mem.arity.symm ▸ Arguments.cons x (.cons p .nil)).eval η) ↔ _
  rw [evalCast]
  rfl

/-- Classically, in every structure, the chosen sentence is exactly the
assertion that every inhabited represented set has an R-minimal member. -/
theorem satisfies_iff_minimal :
    (sentence mem φ).satisfies (Env.empty : Hilbert.Assignment M [] []) ↔
      ∀ p : M.Carrier S, (∃ x, belongs mem M x p) →
        ∃ x, belongs mem M x p ∧ ∀ y, φ.satisfies (Order.endpoints M y x) → ¬ belongs mem M y p := by
  classical
  unfold sentence
  simp only [Formula.satisfies, atomHolds, Formula.satisfies_substitute, Order.endpoints_underQuantifiers]
  constructor
  · intro deny p inhabited
    apply Classical.byContradiction
    intro missing
    apply deny p inhabited
    intro x member
    apply Classical.byContradiction
    intro last
    exact missing ⟨x,member,fun y edge found => last ⟨y,edge,found⟩⟩
  · intro existsMin p inhabited step
    obtain ⟨x,member,minimal⟩ := existsMin p inhabited
    obtain ⟨y,edge,found⟩ := step x member
    exact minimal y edge found

/-- The two literal source sentences agree on every represented set. -/
theorem satisfies_iff_minimumSentence :
    (sentence mem φ).satisfies (Env.empty (M := M)) ↔
      (minimumSentence mem φ).satisfies (Env.empty (M := M)) := by
  rw [satisfies_iff_minimal]
  unfold minimumSentence
  simp only [Formula.satisfies, atomHolds, Formula.satisfies_substitute, Order.endpoints_underQuantifiers]
  rfl

end Item1CounterexampleSource
