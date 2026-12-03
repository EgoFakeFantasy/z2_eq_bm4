import Z2BM4.Converse.DiagramPairing

/-! Pinning parameters by putting their defining diagrams first. The indexing
order is the number domain of a model of Z₂. Only equality of the two tuples
at a coordinate needs to be definable for the prefix induction. -/
namespace Z2BM4.LeastDiagram

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real below belowAt member)
open DiagramFormula (N S)

universe u v w
variable {M : Structure.{0,0,0,u} sig}

/-- Positions below the running index that belong to the parameter prefix
already lie in the set of coordinates on which the tuples agree. -/
private def prefixTest : OpenFormula sig [N,N,S] :=
  let i : Term sig [N] [N,N,S] N := .bvar .here
  .forallE N (.imp (belowAt i (.fvar .here)) (.imp (belowAt i (.fvar (.there .here)))
    (.rel () (.cons i (.cons (.fvar (.there (.there .here))) .nil)))))

theorem prefixInduction (hM : Theory.Models M Z2) (w : Num M) (E : Real M)
    (step : ∀ i, below i w → (∀ j, below j i → member j E) → member i E) :
    ∀ i, below i w → member i E := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) E).pushFree (sort := N) w
  let P (k : Num M) := ∀ j, below j k → below j w → member j E
  have all := DiagramColumns.inductionOnFormula hM prefixTest η P (by
    intro k
    simp only [prefixTest,Formula.satisfies, DiagramColumns.below_read]
    rfl) (fun j hj => (DiagramColumns.below_zero hM j hj).elim) (by
    intro k ih j hj hw
    rcases (DiagramColumns.below_succ hM j k).mp hj with hj | rfl
    · exact ih j hj hw
    · exact step _ hw (fun i hi => ih i hi (DiagramPairing.below_trans hM hi hw)))
  exact fun j hj => all w j hj hj

variable {T : Type v} {L : Type w}

/-- Lexicographic leastness on designated positions of a realisation. A defining
block and the joined diagram use the same coordinates and different predicates
on positions. No well-foundedness of the external number domain is assumed. -/
def Least (val : T → Num M → L) (lt : L → L → Prop) (positions : Num M → Prop)
    (realizes : T → Prop) (t : T) : Prop :=
  realizes t ∧ ∀ u, realizes u → ∀ i, positions i →
    (∀ j, positions j → below j i → val u j = val t j) → ¬ lt (val u i) (val t i)

/-- Put all defining blocks in the initial w positions. The original witness
has a least realization on each block and extends to a realization of the
joined diagram. Its least joined realization retains the entire prefix.
The number and the widths of the blocks need not be standard. -/
theorem least_extension_fixes (hM : Theory.Models M Z2) (val : T → Num M → L)
    (lt : L → L → Prop) (compare : ∀ x y, x = y ∨ lt x y ∨ lt y x)
    (w : Num M) (positions : Num M → Prop) (included : ∀ i, below i w → positions i)
    (block : Num M → Num M) (joined : T → Prop) (part : Num M → T → Prop)
    (restricts : ∀ t, joined t → ∀ b, part b t)
    (old new : T) (extension : joined old) (chosen : Least val lt positions joined new)
    (original : ∀ b, Least val lt (fun i => below i w ∧ block i = b) (part b) old)
    {F : SortContext sig} (equalAt : OpenFormula sig (N::F)) (η : Env M [] F)
    (reads : ∀ i, equalAt.satisfies (η.pushFree i) ↔ val new i = val old i) :
    ∀ i, below i w → val new i = val old i := by
  obtain ⟨E,hE⟩ := DiagramColumns.comprehension_read equalAt (hM _ (.comprehension equalAt)) η
  have eqAt i := (hE i).trans (reads i)
  suffices ∀ i, below i w → member i E from fun i hi => (eqAt i).mp (this i hi)
  apply prefixInduction hM w E
  intro i hi prev
  have agrees j (hj : below j i) := (eqAt j).mp (prev j hj)
  apply (eqAt i).mpr
  rcases compare (val new i) (val old i) with eq | lower | higher
  · exact eq
  · exact ((original (block i)).2 new (restricts new chosen.1 _) i ⟨hi,rfl⟩
      (fun j _ hj => agrees j hj) lower).elim
  · exact (chosen.2 old extension i (included i hi)
      (fun j _ hj => (agrees j hj).symm) higher).elim

end Z2BM4.LeastDiagram
