import Z2BM4.Converse.RowReflection
import Z2BM4.Source.Foundation.BMS.FiniteReflection

/-! Connect the recursively defined rows to the BM4 expansion theorem's
finite reflection interface (Hunter's Lemma 2.6). -/
namespace Z2BM4.RowReflection
open YesMetaZFC.BMS StabilityFrame

universe u
variable {L : Type u} (lt : L → L → Prop) (wf : WellFounded lt)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (h : Nat)

noncomputable def frame : StabilityFrame L where
  lt := lt
  lt_wellFounded := wf
  stableLt := row lt wf h
  stableLt_lt := fun p => ((row_iff lt wf trans h _ _ _).mp p).1

theorem expansionReflection : FiniteReflectionPrinciple (frame lt wf trans h).toStabilityRelations := by
  intro n m input
  let f : Fin (n+m) → L := Fin.addCases input.lower input.upper
  let left (i : Fin n) := i.castAdd m
  let right (j : Fin m) := j.natAdd n
  have fl (i) : f (left i) = input.lower i := Fin.addCases_left i
  have fr (j) : f (right j) = input.upper j := Fin.addCases_right j
  have ab := (row_iff lt wf trans h _ _ _).mp input.lowerBound_stableLt_upperBound
  obtain ⟨g,c⟩ := ab.2.2 (n+m) f (fun j => ∃ i, j = left i)
    (Fin.addCases (fun i => (fl i).symm ▸ trans (input.lower_lt_lowerBound i) ab.1)
      (fun j => (fr j).symm ▸ input.upper_lt_upperBound j))
    (fun i ⟨j,eq⟩ => eq ▸ (fl j).symm ▸ input.lower_lt_lowerBound j)
  have kept (i) : g (left i) = input.lower i := (c.fixes _ ⟨i,rfl⟩).trans (fl i)
  refine ⟨⟨fun j => g (right j), ?_, fun j => c.below _, ?_, ?_, ?_, ?_⟩⟩
  · intro i j
    have lower : lt (input.lower i) (input.upper j) := by
      rcases input.lowerBound_le_upper j with less | eq
      · exact trans (input.lower_lt_lowerBound i) less
      · exact eq ▸ input.lower_lt_lowerBound i
    exact kept i ▸ c.order _ _ ((fl i).symm ▸ (fr j).symm ▸ lower)
  · intro i j k e
    have bound := ((row_iff lt wf trans h _ _ _).mp e).2.1
    exact kept i ▸ c.edges k bound _ _ ((fl i).symm ▸ (fr j).symm ▸ e)
  · intro i j e
    exact c.order _ _ ((fr i).symm ▸ (fr j).symm ▸ e)
  · intro i j k e
    have bound := ((row_iff lt wf trans h _ _ _).mp e).2.1
    exact c.edges k bound _ _ ((fr i).symm ▸ (fr j).symm ▸ e)
  · intro j k lk e
    exact c.boundary k lk _ ((fr j).symm ▸ e)

end Z2BM4.RowReflection
