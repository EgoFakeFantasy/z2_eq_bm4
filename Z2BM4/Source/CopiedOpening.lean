import Z2BM4.Source.RankedReference

namespace Item1CopiedOpening

open YesMetaZFC.BMS Item1Reduction.Copy Item1RankedReference

variable {a : ValidArray} (c : ExpansionContext a)

private def origin (x : Nat) : Slot c :=
  if outer : x < c.parentColumn then .inl ⟨x,outer⟩
  else .inr ⟨(x-c.parentColumn) % c.blockLength, Nat.mod_lt _ c.blockLength_pos⟩

private theorem origin_place (j : Nat) (s : Slot c) : origin c (place c j s) = s := by
  cases s with
  | inl p => simp [origin,place,p.isLt]
  | inr p =>
    simp [origin,place,ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.add_assoc,
      Nat.not_lt_of_le (Nat.le_add_right _ _),Nat.mod_eq_of_lt p.isLt]

private theorem place_origin {x : Nat} (room : x < c.lastIndex) : place c 0 (origin c x) = x := by
  by_cases outer : x < c.parentColumn
  · simp [origin,outer,place]
  · have bound : x-c.parentColumn < c.blockLength := by
      unfold ExpansionContext.blockLength
      omega
    simp [origin,outer,place,Nat.mod_eq_of_lt bound,Nat.add_sub_of_le (Nat.le_of_not_gt outer)]

private theorem room (s : Slot c) : place c 0 s < c.lastIndex := by
  cases s with
  | inl p => exact Nat.lt_trans p.isLt c.parentColumn_lt_lastIndex
  | inr p =>
    have h := p.isLt
    simp only [ExpansionContext.blockLength] at h
    simp only [place,ExpansionContext.copyPosition_zero]
    omega

private theorem foundEdge {m : ValidArray} {r x tag y}
    (hit : ancestorAt m r x tag = some y) :
    isAncestor m.raw r y x = true ∧ entry? m.raw y r = some tag := by
  unfold ancestorAt at hit
  have test : (entry? m.raw y r == some tag) = true := List.find?_some (p := fun z => entry? m.raw z r == some tag) hit
  exact ⟨by simpa [isAncestor] using List.mem_of_find?_eq_some hit, beq_iff_eq.mp test⟩

private theorem copiedEdge {r j n tag} (hj : j ≤ n) (use binder : Slot c)
    (edge : isAncestor a.raw r (place c 0 binder) (place c 0 use) = true)
    (val : entry? a.raw (place c 0 binder) r = some tag) :
    ancestorAt (a.expand n) r (place c j use) (copyTag c r j tag binder) = some (place c j binder) := by
  cases use with
  | inr u => exact ancestor_after_copy c r n j tag hj binder u edge val
  | inl u =>
    cases binder with
    | inr b =>
      have lt := isAncestor_lt edge
      simp only [place, ExpansionContext.copyPosition_zero] at lt
      have ub := u.isLt
      omega
    | inl b =>
      have before := Nat.lt_trans u.isLt c.parentColumn_lt_lastIndex
      obtain ⟨lo,hi,_,upper,less⟩ := ancestor_entries_lt edge
      have live := row_lt_trimHeight_of_entry?_eq_some_of_ne_zero
        ((c.entry?_expandRaw_eq_of_lt_lastIndex n before).trans upper) (by omega)
      apply ancestorAt_eq
      · exact (c.isAncestor_expand_eq_original_of_lt_lastIndex n r live before).trans edge
      · change entry? (a.expand n).raw b r = some tag
        rw [ExpansionContext.entry?_expand_of_lt n _ _ live, c.entry?_expandRaw_goodPart n b.isLt]
        exact val

/-- Each address is a list of (row, tag) instructions carried by the use. -/
abbrev Address := List (Nat × Nat)

def follow (m : ValidArray) (x : Nat) : Address → Option Nat
  | [] => some x
  | (r,tag)::rest => (ancestorAt m r x tag).bind fun y => follow m y rest

/-- Relocation recovers each binder in the original matrix and computes
the new tag using the ordinary BM4 copy formula. -/
def retag (j x : Nat) : Address → Option Address
  | [] => some []
  | (r,tag)::rest => do
    let y ← ancestorAt a r x tag
    let tags ← retag j y rest
    return (r,copyTag c r j tag (origin c y)) :: tags

/-- Every successful old path can still be followed in each physical copy.
This includes paths with repeated rows and paths that enter the shared
prefix and continue there. -/
theorem transport {n j} (hj : j ≤ n) (tags : Address) (x : Slot c) {y}
    (found : follow a (place c 0 x) tags = some y) :
    ∃ moved, retag c j (place c 0 x) tags = some moved ∧
      follow (a.expand n) (place c j x) moved = some (place c j (origin c y)) := by
  induction tags generalizing x with
  | nil =>
    change some (place c 0 x) = some y at found
    cases found
    exact ⟨List.nil,rfl,by simp [follow,origin_place]⟩
  | cons instr tags ih =>
    obtain ⟨r,tag⟩ := instr
    cases p : ancestorAt a r (place c 0 x) tag with
    | none => simp [follow,p] at found
    | some z =>
      simp only [follow,p,Option.bind_some] at found
      obtain ⟨edge,entry⟩ := foundEdge p
      have stored := place_origin c (Nat.lt_trans (isAncestor_lt edge) (room c x))
      let binder := origin c z
      have movedEdge := copiedEdge c hj x binder (stored.symm ▸ edge) (stored.symm ▸ entry)
      obtain ⟨moved,ret,ok⟩ := ih binder (stored.symm ▸ found)
      rw [stored] at ret
      refine ⟨(r,copyTag c r j tag binder) :: moved,?_,?_⟩
      · simp [retag,p,ret,binder]
      · simpa only [follow,movedEdge,Option.bind_some] using ok

/-- Copy arbitrary column decorations along the same layout as the matrix. -/
def copyColumns {α : Type _} (columns : Nat → α) (x : Nat) : α :=
  columns (place c 0 (origin c x))

private theorem finalRoom (tags : Address) {x y} (bound : x < c.lastIndex)
    (found : follow a x tags = some y) : y < c.lastIndex := by
  induction tags generalizing x with
  | nil => exact (Option.some.inj found) ▸ bound
  | cons instr rest ih =>
    cases instr with | mk r tag =>
      cases p : ancestorAt a r x tag with
      | none => simp [follow,p] at found
      | some z =>
        exact ih (Nat.lt_trans (isAncestor_lt (foundEdge p).1) bound) (by simpa [follow,p] using found)

/-- The retagged address reaches the copied decoration, including any
type information carried by the original column. -/
theorem readCopiedColumn {n j} (inside : j ≤ n) (marker : Slot c) (address : Address) {old}
    (path : follow a (place c 0 marker) address = some old) {α : Type _} (columns : Nat → α) :
    ∃ moved z, retag c j (place c 0 marker) address = some moved ∧
      follow (a.expand n) (place c j marker) moved = some z ∧ copyColumns c columns z = columns old := by
  obtain ⟨moved,tag,found⟩ := transport c inside address marker path
  refine ⟨moved, _, tag, found, ?_⟩
  simp only [copyColumns,origin_place,place_origin c (finalRoom c address (room c marker) path)]

end Item1CopiedOpening
