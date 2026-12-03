import Z2BM4.Source.Foundation.BMS.HeightDescent
import Z2BM4.Source.Foundation.BMS.Lemma25
import Z2BM4.Source.Foundation.BMS.WellFoundedness

namespace Item1Reduction

open YesMetaZFC.BMS StabilityFrame

/-- A nonempty family of generated matrices has a least member. -/
theorem least_label (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (P : GeneratedArray → Prop) (inh : ∃ a, P a) :
    ∃ a, P a ∧ ∀ b, P b → a = b ∨ GeneratedStrictDescent a b := by
  obtain ⟨a, ha⟩ := inh
  induction a using wo.wellFounded.induction with
  | h a ih =>
    by_cases smaller : ∃ b, GeneratedStrictDescent b a ∧ P b
    · obtain ⟨b, hba, hb⟩ := smaller
      exact ih b hba hb
    · refine ⟨a, ha, fun b hb => ?_⟩
      rcases wo.trichotomy a b with heq | hab | hba
      · exact Or.inl heq
      · exact Or.inr hab
      · exact False.elim (smaller ⟨b, hba, hb⟩)

private theorem height_le_of_descent {x y : GeneratedArray} (p : GeneratedStrictDescent x y) :
    HeightDescent.height_l x.val ≤ HeightDescent.height_l y.val := by
  induction p with
  | single step => exact HeightDescent.step_le_l step
  | tail _ step ih => exact Nat.le_trans ih (HeightDescent.step_le_l step)

/-- A single row more than the current matrix height suffices to choose a seed. -/
theorem below_taller_seed (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (a : GeneratedArray) (h : Nat) (ha : HeightDescent.height_l a.val < h) :
    GeneratedStrictDescent a ⟨validSeed h, .seed h⟩ := by
  let s : GeneratedArray := ⟨validSeed h, .seed h⟩
  have height : HeightDescent.height_l s.val = h := by
    simp [s, HeightDescent.height_l, raw_validSeed, seed, trimHeight,
      supportHeight_replicate_zero, supportHeight_replicate_one]
  rcases wo.trichotomy a s with heq | h | rev
  · rw [heq, height] at ha; omega
  · exact h
  · have := height_le_of_descent rev; omega

end Item1Reduction

namespace Item1Reduction.Copy

open YesMetaZFC.BMS

variable {a : ValidArray}

/-- Free set parameters attached to the retained prefix or the block being copied. -/
abbrev Slot (c : ExpansionContext a) := Fin c.parentColumn ⊕ Fin c.blockLength

def place (c : ExpansionContext a) (j : Nat) : Slot c → Nat
  | .inl outer => outer.val
  | .inr localSlot => c.copyPosition j localSlot.val

/-- Prefix-to-block and within-block ancestry agree between copy zero and
any chosen copy, measured in the *same* final matrix at every row. -/
theorem ancestry_in_copy {a : ValidArray} (c : ExpansionContext a) (i : Nat)
    (j : Fin (i + 1)) (row : Nat) (source : Slot c) (target : Fin c.blockLength) :
    isAncestor (a.expand i).raw row (place c 0 source) (c.copyPosition 0 target) =
      isAncestor (a.expand i).raw row (place c j source) (c.copyPosition j target) := by
  have bound : j.val ≤ i := by have := j.isLt; omega
  have prefixEq (u v : Nat) (hv : v < (a.expand j.val).raw.length) :
      isAncestor (a.expand i).raw row u v = isAncestor (a.expand j.val).raw row u v :=
    Bool.eq_iff_iff.mpr
      ⟨c.isAncestor_expand_of_le_index bound hv, c.isAncestor_expand_of_ge_index bound hv⟩
  rw [prefixEq _ _ (c.copyPosition_lt_length (Nat.zero_le j.val) target.isLt),
      prefixEq _ _ (c.copyPosition_lt_length (Nat.le_refl j.val) target.isLt)]
  have preservation := c.lemma25_all j.val row
  cases source with
  | inl k => exact preservation.good_to_copy k.isLt target.isLt
  | inr k => exact preservation.inside_copy k.isLt target.isLt

/-- Read every ancestor edge between distinct copies directly from the input
diagram. The deleted vertex is the exit of the old block, and its first
vertex is the entry of each copy. -/
theorem ancestry_between_copies (c : ExpansionContext a) {n i j k u v : Nat}
    (copies : i < j) (lastCopy : j ≤ n) (hu : u < c.blockLength) (hv : v < c.blockLength) :
    isAncestor (a.expand n).raw k (c.copyPosition i u) (c.copyPosition j v) = true ↔
      k < c.maximalRow ∧ isAncestor a.raw k (c.parentColumn + u) c.lastIndex = true ∧
      (v = 0 ∨ isAncestor a.raw k c.parentColumn (c.parentColumn + v) = true) := by
  have target := c.copyPosition_lt_length (Nat.le_refl j) hv
  refine (Iff.intro (c.isAncestor_expand_of_le_index lastCopy target)
    (c.isAncestor_expand_of_ge_index lastCopy target)).trans ?_
  have inside (low : k < c.maximalRow) :
      isAncestor (a.expand j).raw k (c.copyPosition j 0) (c.copyPosition j v) =
        isAncestor a.raw k c.parentColumn (c.parentColumn + v) := by
    rw [← c.inside_copy_all_rows j k c.blockLength_pos hv]
    simpa only [Nat.add_zero] using c.isAncestor_expand_copy_zero_eq_original j k
      (leftLocal := 0) hv (Nat.lt_of_lt_of_le low (c.maximalRow_le_trimHeight_expandRaw (by omega)))
  constructor
  · intro edge
    obtain ⟨low, toFirst⟩ := c.earlier_ancestor_later_first_of_ancestor hu hv copies (Nat.le_refl j) edge
    refine ⟨low, c.original_last_ancestor_of_copy_ancestor_later_first copies low hu toFirst, ?_⟩
    exact (c.first_later_nonstrict_ancestor_of_earlier_ancestor hu hv copies (Nat.le_refl j) edge).imp_right
      (fun e => (inside low) ▸ e)
  · rintro ⟨low, toExit, fromFirst⟩
    have boundary := c.previous_to_next_all_rows (Nat.zero_lt_succ i) k low hu
    simp only [Nat.succ_sub_one] at boundary
    rw [boundary] at toExit
    have toNext := c.isAncestor_expand_of_ge_index (Nat.succ_le_of_lt copies)
      (c.copyPosition_lt_length (Nat.le_refl (i+1)) c.blockLength_pos) toExit
    have toFirst : isAncestor (a.expand j).raw k (c.copyPosition i u) (c.copyPosition j 0) = true := by
      rcases Nat.eq_or_lt_of_le (Nat.succ_le_of_lt copies) with eq | before
      · subst j
        exact toNext
      · exact isAncestor_trans toNext (c.first_copy_ancestor_of_lt (Nat.le_refl j) before low)
    rcases fromFirst with rfl | edge
    · exact toFirst
    · exact isAncestor_trans toFirst ((inside low).symm ▸ edge)

/-- One fixed seed supplies arbitrarily many vertices at the same reference
levels. On distinct vertices in increasing order the surviving types are
exactly 0 through h-1, independently of the reply n. -/
theorem seed_copy_levels (h n : Nat) {i j k : Nat} (before : i < j) (lastCopy : j ≤ n) :
    isAncestor ((validSeed (h+1)).expand n).raw k i j = true ↔ k < h := by
  let c : ExpansionContext (validSeed (h+1)) := {
    lastIndex := 1, parentColumn := 0, maximalRow := h
    array_length := by simp [raw_validSeed, seed]
    maximal_row_eq := by simpa only [raw_validSeed] using maximalParentRow_seed_succ h
    parent_eq := by simpa only [raw_validSeed] using parent_seed_one_of_lt (Nat.lt_succ_self h) }
  have pos (p : Nat) : c.copyPosition p 0 = p := by
    simp [c, ExpansionContext.copyPosition, ExpansionContext.copyStart, ExpansionContext.blockLength]
  rw [← pos i, ← pos j]
  exact ⟨fun edge => (c.earlier_ancestor_later_first_of_ancestor
    c.blockLength_pos c.blockLength_pos before lastCopy edge).1,
    fun low => c.first_copy_ancestor_of_lt lastCopy before low⟩

end Item1Reduction.Copy

namespace Item1Reduction.Oracle

open YesMetaZFC.BMS StabilityFrame

def seedMatrix (height : Nat) : GeneratedArray := ⟨validSeed height, .seed height⟩

end Item1Reduction.Oracle
