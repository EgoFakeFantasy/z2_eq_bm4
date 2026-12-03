import Z2BM4.Source.IntrinsicDescriptor
import Z2BM4.Source.IntrinsicMachine

namespace Item1IntrinsicDescriptorMachine

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptor

variable {I : Structure sig}

theorem lower (t : Tag I) (p : Param t) :
    Item1IntrinsicMachine.Below row (args t p) (row t) := by
  cases t with
  | marker => exact nomatch p
  | base t =>
    obtain ⟨r,t⟩ := t
    cases t with
    | mem => exact nomatch p
    | bot | eqv => rintro _ ⟨i,h⟩; simp [args,Item1IntrinsicQuantified.args] at h
    | kont a | all _ a =>
      rintro _ ⟨(_|i),h⟩
      · cases h; exact Nat.lt_succ_self _
      · simp [args,Item1IntrinsicQuantified.args] at h
    | proc a b =>
      rintro _ ⟨(_|(_|i)),h⟩
      · cases h; exact Nat.lt_succ_of_le (Nat.le_max_left _ _)
      · cases h; exact Nat.lt_succ_of_le (Nat.le_max_right _ _)
      · simp [args,Item1IntrinsicQuantified.args] at h

end Item1IntrinsicDescriptorMachine
