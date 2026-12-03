import Z2BM4.Source.Reduction

namespace Item1RankedReference

open YesMetaZFC.BMS Item1Reduction.Copy

section Transport

variable {a : ValidArray} (c : ExpansionContext a)

/-- A closure can name a more distant binder by the entry at its rank.
Entries strictly increase along each row's parent chain, so this lookup
can distinguish the binder from intervening parents. -/
def ancestorAt (m : ValidArray) (r use tag : Nat) : Option Nat :=
  (ancestorChain (parent r m.raw) use use).find? fun x => entry? m.raw x r == some tag

theorem ancestorAt_eq {m : ValidArray} {r use tag x : Nat}
    (edge : isAncestor m.raw r x use = true) (value : entry? m.raw x r = some tag) :
    ancestorAt m r use tag = some x := by
  let chain := ancestorChain (parent r m.raw) use use
  let hasTag := fun z => entry? m.raw z r == some tag
  have mem (z : Nat) : z ∈ chain ↔ isAncestor m.raw r z use = true := by simp [chain, isAncestor]
  change chain.find? hasTag = some x
  cases hit : chain.find? hasTag with
  | none =>
    exact False.elim (List.find?_eq_none.mp hit x ((mem x).2 edge) (by simp [hasTag, value]))
  | some z =>
    have alt := (mem z).1 (List.mem_of_find?_eq_some hit)
    have found : hasTag z = true := List.find?_some hit
    have same : entry? m.raw z r = some tag := beq_iff_eq.mp found
    have distinct {i j} (lt : isAncestor m.raw r i j = true)
        (left : entry? m.raw i r = some tag) (right : entry? m.raw j r = some tag) : False := by
      obtain ⟨a,b,ea,eb,ab⟩ := ancestor_entries_lt lt
      rw [left] at ea
      rw [right] at eb
      cases ea; cases eb; omega
    rcases ancestors_comparable alt edge with eq | lt | lt
    · exact congrArg some eq
    · exact False.elim (distinct lt value same)
    · exact False.elim (distinct lt same value)

private theorem living_row {r n parentCol target : Nat} (before : target < c.lastIndex)
    (edge : isAncestor a.raw r parentCol target = true) :
    r < trimHeight (expandRaw a.raw n) := by
  obtain ⟨x,y,_,last,lt⟩ := ancestor_entries_lt edge
  exact row_lt_trimHeight_of_entry?_eq_some_of_ne_zero
    ((c.entry?_expandRaw_eq_of_lt_lastIndex n before).trans last) (by omega)

private theorem target_before (use : Fin c.blockLength) : c.copyPosition 0 use < c.lastIndex := by
  have room := use.isLt
  simp only [ExpansionContext.blockLength] at room
  rw [c.copyPosition_zero]; omega

private theorem move_edge {r n j : Nat} (hj : j ≤ n) (src : Slot c) (use : Fin c.blockLength)
    (survives : r < trimHeight (expandRaw a.raw n)) :
    isAncestor (a.expand n).raw r (place c j src) (c.copyPosition j use) =
      isAncestor a.raw r (place c 0 src) (c.copyPosition 0 use) :=
  (ancestry_in_copy c n ⟨j,Nat.lt_succ_of_le hj⟩ r src use).symm.trans
    (c.isAncestor_expand_eq_original_of_lt_lastIndex n r survives (target_before c use))

/-- Compute the new reference tag from source data and the copy number
with the numerical update used by BM4 itself. -/
def copyTag (r j tag : Nat) : Slot c → Nat
  | .inl _ => tag
  | .inr b => ExpansionContext.copiedValue a.raw c.badPart c.maximalRow c.parentColumn
      j b r tag (a.raw[c.lastIndex]?.getD [])

/-- A rank-r reference can be relocated for every copy, even if new
parents intervene. Read the relocated tag along the rank-r ancestor chain
to recover the relocated binder column. No condition on the pivot rank
or on the number of intervening copies is needed. -/
theorem ancestor_after_copy (r n j tag : Nat) (hj : j ≤ n)
    (binder : Slot c) (use : Fin c.blockLength)
    (edge : isAncestor a.raw r (place c 0 binder) (c.copyPosition 0 use) = true)
    (value : entry? a.raw (place c 0 binder) r = some tag) :
    ancestorAt (a.expand n) r (c.copyPosition j use) (copyTag c r j tag binder) =
      some (place c j binder) := by
  have survives := living_row c (n := n) (target_before c use) edge
  apply ancestorAt_eq ((move_edge c hj binder use survives).trans edge)
  rw [ExpansionContext.entry?_expand_of_lt n _ _ survives]
  cases binder with
  | inl b => exact (c.entry?_expandRaw_goodPart n b.isLt).trans value
  | inr b =>
    have hRow := Nat.lt_of_lt_of_le survives
      (trimHeight_le_of_uniform (uniformHeight_expandRaw (HeightDescent.uniform_l a)))
    obtain ⟨col, val, hcol, hval⟩ := c.exists_badPart_entry (HeightDescent.uniform_l a) b.isLt hRow
    have localValue : entry? c.badPart b r = some tag := by
      rw [c.entry?_badPart b.isLt]
      simpa only [place, c.copyPosition_zero] using value
    have atSlot : entry? c.badPart b r = some val := by rw [entry?, hcol]; exact hval
    have eq : val = tag := Option.some.inj (atSlot.symm.trans localValue)
    subst val
    exact (c.entry?_expandRaw_copy hj b.isLt).trans (ExpansionContext.entry?_copyBlock _ _ _ _ _ _ _ _ _ _ hcol hval)

/-- Relocate a column from the prefix or the source block into copy `j`. -/
def copyColumn (c : ExpansionContext a) (j x : Nat) : Nat :=
  if x < c.parentColumn then x else c.copyPosition j (x - c.parentColumn)

end Transport

end Item1RankedReference
