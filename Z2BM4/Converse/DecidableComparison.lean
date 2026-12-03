import Z2BM4.Converse.PaddedComparison
import Mathlib.Computability.RE

namespace Z2BM4.Comparison

open YesMetaZFC.BMS.StabilityFrame

/-- Existence of a numerical path witness is recursively enumerable in the two endpoints. -/
private theorem existsWitnessRE (test : Nat → Nat) (check : Nat.Primrec test) :
    REPred (fun p : Nat × Nat => ∃ n, test (Nat.pair (Nat.pair p.1 p.2) n) = 1) := by
  have input : Primrec (fun p : (Nat × Nat) × Nat => Nat.pair (Nat.pair p.1.1 p.1.2) p.2) :=
    Primrec₂.natPair.comp (Primrec₂.natPair.comp (Primrec.fst.comp Primrec.fst)
      (Primrec.snd.comp Primrec.fst)) Primrec.snd
  have valid : PrimrecPred (fun p : (Nat × Nat) × Nat =>
      test (Nat.pair (Nat.pair p.1.1 p.1.2) p.2) = 1) :=
    Primrec.eq.comp ((Primrec.nat_iff.mpr check).comp input) (Primrec.const 1)
  have search : Partrec (fun p : Nat × Nat => Nat.rfind (fun n => Part.some (decide (test (Nat.pair (Nat.pair p.1 p.2) n) = 1)))) :=
    Partrec.rfind valid.decide.to_comp.partrec
  apply search.dom_re.of_eq
  intro p
  constructor
  · rintro ⟨n, found, _⟩
    exact ⟨n,of_decide_eq_true (Part.mem_some_iff.mp found).symm⟩
  · rintro ⟨n, witness⟩
    exact ⟨n, Part.mem_some_iff.mpr (decide_eq_true witness).symm, fun {_} _ => trivial⟩

/-- The finite-height padded comparison is a recursive relation on natural numbers. -/
theorem computablePadded (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h : Nat) :
    ComputablePred (fun p : Nat × Nat => Padded h p.1 p.2) := by
  apply ComputablePred.computable_iff_re_compl_re'.2
  exact ⟨(existsWitnessRE _ (yesPR h)).of_eq (fun p => yesSpec wo h p.1 p.2),
    (existsWitnessRE _ (noPR h)).of_eq (fun p => noSpec wo h p.1 p.2)⟩

end Z2BM4.Comparison
