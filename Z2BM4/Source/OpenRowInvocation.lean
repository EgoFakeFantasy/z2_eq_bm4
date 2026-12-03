import Z2BM4.Source.CopiedOpening

namespace Item1OpenRowInvocation

open YesMetaZFC.BMS StabilityFrame Item1Reduction.Copy

open Item1CopiedOpening (follow retag copyColumns)

/-- Two extra copies make the expansion strict even for a one-column block
and zero saved fuel. Any larger saved grade adds columns at the same height. -/
def reload (a : GeneratedArray) (d : Nat) : GeneratedArray :=
  ⟨a.val.expand (d+2),.expand a.property _⟩

theorem invoke {a : GeneratedArray} (c : ExpansionContext a.val) (d : Nat) :
    GeneratedStep (reload a d) a ∧ HeightDescent.height_l (reload a d).val ≤ HeightDescent.height_l a.val := by
  refine ⟨⟨⟨d+2,rfl⟩,?_⟩,HeightDescent.expand_le_l ..⟩
  intro eq
  have length := c.length_expand (d+2)
  have original := c.length_expand_zero
  rw [c.length_expand] at original
  change a.val.expand (d+2) = a.val at eq
  rw [eq,c.array_length] at length
  have bound := Nat.mul_le_mul_right c.blockLength (show 3 ≤ d+2+1 by omega)
  simp only [Nat.zero_add,Nat.one_mul] at original
  have := c.blockLength_pos
  omega

/-- A path represents an actual heap slot. The path may leave the copied
block and use any number of ancestors in the same row. -/
def AtPort {a : ValidArray} (cols : Nat → Nat) (marker : Nat)
    (path : Item1CopiedOpening.Address) (addr : Nat) : Prop :=
  ∃ z, follow a marker path = some z ∧ cols z = addr

/-- The frame's incoming and saved references may come from different
places in the old matrix. Their new tags are computed by the ordinary copy. -/
theorem transportPort {a : GeneratedArray} (c : ExpansionContext a.val) (cols : Nat → Nat)
    (marker : Slot c) (path : Item1CopiedOpening.Address) {addr}
    (old : AtPort (a := a.val) cols (place c 0 marker) path addr) (d : Nat)
    {j : Nat} (inside : j ≤ d+2) :
    ∃ moved, retag c j (place c 0 marker) path = some moved ∧
      AtPort (a := (reload a d).val) (copyColumns c cols) (place c j marker) moved addr := by
  obtain ⟨z,found,label⟩ := old
  obtain ⟨moved,z',change,kept,same⟩ := Item1CopiedOpening.readCopiedColumn c inside marker path found cols
  exact ⟨moved,change,z',kept,same.trans label⟩

end Item1OpenRowInvocation
