import Z2BM4.Source.Reduction

namespace Item1OracleExecution

open YesMetaZFC.BMS StabilityFrame Item1Reduction.Oracle

def allowance (h b : Nat) : GeneratedArray :=
  ⟨(validSeed (h+1)).expand (b+1), .expand (.seed _) _⟩

theorem enter (h b : Nat) : GeneratedStep (allowance h b) (seedMatrix (h+1)) := by
  refine ⟨⟨b+1,rfl⟩, ?_⟩
  intro eq
  have low := HeightDescent.diagonal_le_l h (b+1)
  change (validSeed (h+1)).expand (b+1) = validSeed (h+1) at eq
  rw [← SeedExpansion.expand_l,eq] at low
  simp [HeightDescent.height_l, raw_validSeed, seed, trimHeight, supportHeight_replicate_zero,
    supportHeight_replicate_one] at low
  omega

end Item1OracleExecution
