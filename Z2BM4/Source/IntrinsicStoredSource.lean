import Z2BM4.Source.IntrinsicComprehensionLeaf
import Z2BM4.Source.IntrinsicSourceTree

namespace Item1IntrinsicStoredSource

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicQuantified (N rank read kont)

open Item1IntrinsicDescriptor (Tag)

open Item1IntrinsicDeclarationHistory (Recipe)

open Item1IntrinsicComprehensionLeaf (B)

variable {I : Structure sig} {F : SortContext sig} {V d : Nat} {Γ : List (Tag I)}

abbrev recipe (φ : OpenFormula sig (N::F)) (η : Env I [] F) : Recipe I := ⟨F,φ,η⟩

/-- Source provenance covers the complete emitted computation, including
the future witness handler and both directions at every numeral. -/
theorem sourced (φ : OpenFormula sig (N::F)) (η : Env I [] F)
    (cap : rank φ + 20 ≤ V) (fuel : 20 ≤ d)
    (k : Var Γ (B (kont (read (Item1Comprehension.comprehension language.toMembership φ) η)))) :
    Item1IntrinsicSourceTree.Sourced (Item1IntrinsicComprehensionLeaf.source φ η cap fuel k) := by
  obtain ⟨d,rfl⟩ : ∃ e, d = e+6 := ⟨d-6,by omega⟩
  constructor
  · exact ⟨recipe φ η,rfl⟩
  · intro Y
    repeat' first | constructor | (intro x)

open Item1IntrinsicComprehensionLeaf (Emitter)

def EmitterSourced {a : OpenFormula sig F} (producer : Emitter a) : Prop :=
  ∀ (I : Structure sig) (η : Env I [] F) (V d) (cap : producer.bound ≤ V) (fuel : producer.bound ≤ d)
    (Γ) (k : Var Γ (B (kont (read a η)))), Item1IntrinsicSourceTree.Sourced (producer.emit I η V d cap fuel k)

private theorem generalizeSourced {s} {a : OpenFormula sig (s::F)} (producer : Emitter a)
    (h : EmitterSourced producer) : EmitterSourced (Item1IntrinsicComprehensionLeaf.generalize producer) := by
  intro I η V d cap fuel Γ k
  cases d with
  | zero => change producer.bound + rank a + 5 ≤ 0 at fuel; omega
  | succ d =>
    constructor
    · intro x; apply h
    · trivial

private theorem closeSourced : {F : SortContext sig} → (a : OpenFormula sig F) → (p : Emitter a) →
    EmitterSourced p → EmitterSourced (Item1IntrinsicComprehensionLeaf.close a p)
  | List.nil,_,_,h => h
  | s::_,a,p,h => closeSourced (a.forallFreeTop s) (Item1IntrinsicComprehensionLeaf.generalize p) (generalizeSourced p h)

/-- Universal closure of the comprehension axiom preserves provenance for
every future number or set supplied to its bound parameters. -/
theorem closedSourced (φ : OpenFormula sig (N::F)) :
    EmitterSourced (Item1IntrinsicComprehensionLeaf.closed φ) := by
  apply closeSourced
  intro I η V d cap fuel Γ k
  change rank φ + 20 ≤ d at fuel
  exact sourced φ η cap (by omega) k

theorem closedSourceSourced {G} (φ : OpenFormula sig (N::F)) :
    EmitterSourced (Item1IntrinsicComprehensionLeaf.closedSource (G := G) φ) := by
  intro I η V d cap fuel Γ k
  apply closedSourced

end Item1IntrinsicStoredSource
