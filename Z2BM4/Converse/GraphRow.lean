import Z2BM4.Converse.FiniteDiagramCode

/-! Row reflection using finite words of numerical pairs. Every functional
graph on an internal finite interval has such a word in the model. -/
namespace Z2BM4.GraphRow
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real pair pairAt column)
universe u
variable {M : Structure.{0,0,0,u} sig}

def entry (f i x : NT B F) : Formula sig B F := FiniteDiagramCode.readAt f (pairAt i x)

def EntryValue (f i x : Num M) : Prop := FiniteDiagramCode.Reads f (pair i x)

theorem entry_read (η : Env M B F) (f i x : NT B F) :
    (entry f i x).satisfies η ↔ EntryValue (f.eval η) (i.eval η) (x.eval η) :=
  FiniteDiagramCode.readAt_iff η f (pairAt i x)

abbrev rowStep := DiagramFormula.rowStepWith @entry
abbrev Tuple := @DiagramFormula.TupleWith M EntryValue
abbrev TupleBelow := @DiagramFormula.TupleBelowWith M EntryValue
abbrev Copies := @DiagramFormula.CopiesWith M EntryValue
abbrev CodedReflects := @DiagramFormula.CodedReflectsWith M EntryValue

private abbrev bv {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
private abbrev wk {B F : SortContext sig} (t : NT B F) := t.weakenBound N

/-- The object formula for a numerical word with one entry at each index below n. -/
def tupleAt (n f : NT B F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk n)) <| .existsE N <|
    .conj (GraphRow.entry (wk (wk f)) (bv (.there .here)) (bv .here)) <| .forallE N <|
      .imp (GraphRow.entry (wk (wk (wk f))) (bv (.there (.there .here))) (bv .here)) (.equal (bv .here) (bv (.there .here)))

theorem tuple_read (n f : NT B F) (η : Env M B F) :
    (tupleAt n f).satisfies η ↔ Tuple (n.eval η) (f.eval η) := by
  simp only [tupleAt,Formula.satisfies,DiagramColumns.below_read,GraphRow.entry_read,wk,Term.eval_weakenBound]
  rfl

theorem rowStep_local (a b k h : Num M) (o H K : Real M)
    (agree : ∀ l x y, DiagramFormula.precedesStage o b k l y →
      (DiagramFormula.historyEntry H l x y ↔ DiagramFormula.historyEntry K l x y)) :
    rowStep.satisfies (DiagramFormula.assignment a b k h o H) ↔
      rowStep.satisfies (DiagramFormula.assignment a b k h o K) :=
  DiagramFormula.rowStepWith_local @entry EntryValue (fun η => entry_read η) a b k h o H K agree

theorem rowStep_order_congr (a b k h : Num M) (o o' H : Real M)
    (same : ∀ x y, DiagramFormula.labelLess o x y ↔ DiagramFormula.labelLess o' x y) :
    rowStep.satisfies (DiagramFormula.assignment a b k h o H) ↔
      rowStep.satisfies (DiagramFormula.assignment a b k h o' H) :=
  DiagramFormula.rowStepWith_order_congr @entry EntryValue (fun η => entry_read η) a b k h o o' H same

theorem rowStep_copy (a b k h : Num M) (o H : Real M)
    (trans : ∀ {x y z}, DiagramFormula.labelLess o x y → DiagramFormula.labelLess o y z → DiagramFormula.labelLess o x z) :
    rowStep.satisfies (DiagramFormula.assignment a b k h o H) ↔ DiagramFormula.labelLess o a b ∧
      DiagramFormula.indexBelow k h ∧ CodedReflects (DiagramFormula.labelLess o) (DiagramFormula.historyEntry H) h k a b :=
  DiagramFormula.rowStepWith_copy @entry EntryValue (fun η => entry_read η) a b k h o H trans

/-- The coding follows from Z₂ even when n is nonstandard in M. -/
theorem code (hM : Theory.Models M Z2) (P : Real M) (n : Num M)
    (functional : FiniteDiagramCode.Functional P n) :
    ∃ f, ∀ i, DiagramFormula.indexBelow i n → ∀ x, EntryValue f i x ↔ column P i x := by
  obtain ⟨f,spec⟩ := FiniteDiagramCode.codeGraph hM P n functional
  exact ⟨f,fun i hi x => (spec i x).trans (and_iff_right hi)⟩

end Z2BM4.GraphRow
