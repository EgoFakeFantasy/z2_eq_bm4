import Z2BM4.Source.IntrinsicGeometry
import Z2BM4.Source.OpenEqualityRouting

namespace Item1IntrinsicAllocation

open YesMetaZFC.BMS StabilityFrame

open Item1IntrinsicGeometry (World)

open Item1OpenEqualityRouting (position)

/-- The suffix pays for one allocation. The live program and its reserved
closure binder both lie in the portion that survives. -/
structure Site (w : World) (row : Nat) where
  binder : Nat
  reserved : isAncestor w.matrix.val.raw row binder w.active = true
  room : w.active + 1 < w.matrix.val.raw.length

private theorem untrim (v : BMSArray) (k j : Nat) : parent k (trimZeroRows v) j = parent k v j := by
  by_cases live : k < trimHeight v
  · exact parent_trimZeroRows_of_lt _ live _
  · rw [parent_trimZeroRows_eq_none_of_le _ (Nat.le_of_not_gt live)]
    cases eq : parent k v j with
    | none => rfl
    | some i =>
      obtain ⟨_,_,_,found,gt⟩ := parent_some_entry_lt eq
      exact (live (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero found (by omega))).elim

private theorem keptParent {a : GeneratedArray} {u i : Nat} (room : i < a.val.raw.length-u) (r : Nat) :
    parent r (position a u).val.raw i = parent r a.val.raw i := by
  change parent r (zeroIterate u a.val).raw i = _
  rw [raw_zeroIterate,untrim]
  apply parent_eq_of_entry?_eq_below
  · simp; omega
  · omega
  · intro j before s
    simp only [entry?,List.getElem?_take_of_lt (show j < a.val.raw.length-u by omega)]

def Site.install {w row} (s : Site w row) (fresh : Nat) : World where
  matrix := position w.matrix 1
  labels i := if i = s.binder then fresh else w.labels i
  active := w.active
  inside := by
    change w.active < (zeroIterate 1 w.matrix.val).raw.length
    rw [length_zeroIterate]; have := s.room; omega

/-- The allocator executes one zero expansion of the matrix it actually
receives. Its active column is retained. -/
theorem Site.step {w row} (s : Site w row) (fresh : Nat) :
    GeneratedStep (s.install fresh).matrix w.matrix :=
  w.matrix.val.step_expand_zero_of_pos (by have := w.inside; omega)

@[simp] theorem Site.installReserved {w row} (s : Site w row) (fresh : Nat) :
    (s.install fresh).labels s.binder = fresh := if_pos rfl

theorem Site.installLabel {w row} (s : Site w row) (fresh : Nat) {marker : Nat} (old : marker ≠ s.binder) :
    (s.install fresh).labels marker = w.labels marker := if_neg old

theorem Site.installParents {w row} (s : Site w row) (fresh : Nat) {marker : Nat} (inside : marker ≤ w.active)
    (r : Nat) : parent r (s.install fresh).matrix.val.raw marker = parent r w.matrix.val.raw marker :=
  keptParent (by have := s.room; omega) r

theorem Site.installEdges {w row} (s : Site w row) (fresh : Nat) {marker origin : Nat}
    (inside : marker ≤ w.active) (r : Nat) :
    isAncestor (s.install fresh).matrix.val.raw r origin marker = isAncestor w.matrix.val.raw r origin marker :=
  isAncestor_congr_below (fun _ le => s.installParents fresh (Nat.le_trans le inside) r)

end Item1IntrinsicAllocation
