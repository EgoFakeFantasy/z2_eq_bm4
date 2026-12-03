import Mathlib.Logic.ExistsUnique
import Z2BM4.Converse.FirstGap
import Z2BM4.Converse.DiagramRecursion

/-! Numerical selection in an arbitrary Henkin model of Z₂. The selector
is one real in the model, including when the diagram parameters or the
length of the required output word are nonstandard. -/
namespace Z2BM4.FirstGap

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column columnAt below belowAt zero)
universe u
variable {M : Structure.{0,0,0,u} sig}

private def outputFormula : OpenFormula sig [N,N,S] :=
  let G : DiagramFormula.ST [] [N,N,S] := .fvar (.there (.there .here))
  let i : NT [] [N,N,S] := .fvar .here
  let y : NT [] [N,N,S] := .fvar (.there .here)
  let z : NT [N] [N,N,S] := .bvar .here
  let inFiber := columnAt (G.weakenBound N) (i.weakenBound N) z
  .disj (.conj (columnAt G i y) (.forallE N (.imp (belowAt z (y.weakenBound N)) (.neg inFiber))))
    (.conj (.equal y (Term.app (σ := sig) Func.zero .nil)) (.neg (.existsE N inFiber)))

/-- The unique output is the least number in a nonempty fibre and zero
in an empty fibre. -/
theorem leastOutputsExact (hM : Theory.Models M Z2) (G : Real M) :
    ∃ K : Real M, (∀ i, ∃! y, column K i y) ∧ ∀ i y, column K i y ↔
      (column G i y ∧ ∀ v, below v y → ¬column G i v) ∨ (y = zero M ∧ ¬∃ v, column G i v) := by
  obtain ⟨K,k⟩ := graphOfFormula hM outputFormula ((Env.empty (M := M)).pushFree G)
  have spec i y : column K i y ↔
      (column G i y ∧ ∀ v, below v y → ¬column G i v) ∨ (y = zero M ∧ ¬∃ v, column G i v) := by
    apply (k i y).trans
    simp only [outputFormula,Formula.satisfies,DiagramColumns.column_read,
      DiagramColumns.below_read,Term.eval_weakenBound]
    rfl
  refine ⟨K,?_,spec⟩
  intro i
  by_cases occupied : ∃ v, column G i v
  · let φ : OpenFormula sig [N,N,S] := columnAt (.fvar (.there (.there .here))) (.fvar (.there .here)) (.fvar .here)
    obtain ⟨P,p⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension _))
      (((Env.empty (M := M)).pushFree G).pushFree i)
    have fiber v : member v P ↔ column G i v := p v
    obtain ⟨v,iv⟩ := occupied
    obtain ⟨y,yp,least⟩ := DiagramRecursion.numberMinimum hM P ⟨v,(fiber v).mpr iv⟩
    have iy := (fiber y).mp yp
    have minimal u (uy : below u y) (iu : column G i u) := least u uy ((fiber u).mpr iu)
    refine ⟨y,(spec i y).mpr (.inl ⟨iy,minimal⟩),?_⟩
    intro z iz
    rcases (spec i z).mp iz with ⟨gz,minz⟩ | ⟨_,empty⟩
    · rcases DiagramPairing.below_trichotomy hM z y with zy | eq | yz
      · exact (minimal z zy gz).elim
      · exact eq
      · exact (minz y yz iy).elim
    · exact (empty ⟨y,iy⟩).elim
  · refine ⟨zero M,(spec i _).mpr (.inr ⟨rfl,occupied⟩),?_⟩
    intro z iz
    rcases (spec i z).mp iz with ⟨gz,_⟩ | deflt
    · exact (occupied ⟨z,gz⟩).elim
    · exact deflt.1

theorem leastOutputs (hM : Theory.Models M Z2) (G : Real M) :
    ∃ K : Real M, (∀ i, ∃! y, column K i y) ∧
      ∀ i y, column K i y → (∃ v, column G i v) → column G i y := by
  obtain ⟨K,total,spec⟩ := leastOutputsExact hM G
  refine ⟨K,total,?_⟩
  intro i y iy inhabited
  rcases (spec i y).mp iy with chosen | deflt
  · exact chosen.1
  · exact (deflt.2 inhabited).elim

end Z2BM4.FirstGap
