import Z2BM4.Converse.OrdinalCut
import Z2BM4.Converse.ExpansionReflection
import Z2BM4.Source.Foundation.BMS.FinitePatternDescent

namespace Z2BM4.RowReflection
open YesMetaZFC.BMS StabilityFrame

/-- Well-ordering of the actual generated matrices in the metatheory. The
fixed-height frame has ordinal labels and uses the row relations defined by
finite diagrams. Each invocation of the upstream expansion theorem uses only
the combinatorial properties of BM4. -/
theorem matrixWellOrder : StrictWellOrder GeneratedArray GeneratedStrictDescent := by
  let L := WithTop Ordinal.{0}
  let less : L → L → Prop := (· < ·)
  let wf : WellFounded less := wellFounded_lt
  have trans {a b c : L} : less a b → less b c → less a c := lt_trans
  let F (h : Nat) := frame less wf trans h
  apply FinitePatternDescent.wellOrder_l F
  · intro h
    apply FinitePatternDescent.reflects_cut_of_full_l (expansionReflection less wf trans h)
    exact fun _ _ => ⟨h,fun _ edge => ((row_iff less wf trans h _ _ _).mp edge).2.1⟩
  · exact fun _ => fun ab bc => trans ab bc
  · intro h k a b c _ ab bc
    exact transitive less wf trans ab bc
  · intro h
    apply Classical.choice
    obtain ⟨a,b,c,ab,bc,rows⟩ := ordinalSeed.{0} h
    exact ⟨FinitePatternDescent.seed_l (Nat.le_refl h) ⟨a,b,c,ab,bc,rows⟩⟩

end Z2BM4.RowReflection
