import Z2BM4.Source.OpenRowInvocation

namespace Item1OpenWitnessEdges

open YesMetaZFC.BMS StabilityFrame

open Item1OpenRowInvocation (reload)

variable {M h H size rows : Nat}

open Item1Reduction.Copy (Slot place)

open Item1RankedReference (ancestorAt ancestorAt_eq)

open Item1CopiedOpening (follow retag copyColumns)

open Item1OpenRowInvocation (AtPort)

/-- A stored capture is reached from its marker along the specified rows.
Column entry tags may change as those columns are copied. -/
def Attached (a : ValidArray) (cols : Nat → Nat) (marker : Nat) (rs : List Nat) (addr : Nat) : Prop :=
  ∃ path : Item1CopiedOpening.Address, path.map Prod.fst = rs ∧ AtPort (a := a) cols marker path addr

private theorem retagRows {a : ValidArray} (c : ExpansionContext a) (j x : Nat)
    (path moved : Item1CopiedOpening.Address) (eq : retag c j x path = some moved) :
    moved.map Prod.fst = path.map Prod.fst := by
  induction path generalizing x moved with
  | nil => cases eq; rfl
  | cons head tail ih =>
    obtain ⟨r,tag⟩ := head
    cases link : ancestorAt a r x tag with
    | none => simp [retag,link] at eq
    | some y =>
      cases rest : retag c j y tail with
      | none => simp [retag,link,rest] at eq
      | some zs =>
        simp [retag,link,rest] at eq
        subst moved
        exact congrArg (r :: ·) (ih y zs rest)

private theorem attachedCopy {a : GeneratedArray} (c : ExpansionContext a.val) (cols)
    (s : Slot c) {rs addr j d} (inside : j ≤ d+2)
    (found : Attached a.val cols (place c 0 s) rs addr) :
    Attached (reload a d).val (copyColumns c cols) (place c j s) rs addr := by
  obtain ⟨path,rows,old⟩ := found
  obtain ⟨moved,eq,hit⟩ := Item1OpenRowInvocation.transportPort c cols s path old d inside
  exact ⟨moved,(retagRows c j _ path moved eq).trans rows,hit⟩

private theorem trimmedParents (v : BMSArray) (k i : Nat) :
    parent k (trimZeroRows v) i = parent k v i := by
  by_cases live : k < trimHeight v
  · exact parent_trimZeroRows_of_lt _ live _
  · rw [parent_trimZeroRows_eq_none_of_le _ (Nat.le_of_not_gt live)]
    cases eq : parent k v i with
    | none => rfl
    | some j =>
      obtain ⟨_,_,_,found,gt⟩ := parent_some_entry_lt eq
      exact (live (row_lt_trimHeight_of_entry?_eq_some_of_ne_zero found (by omega))).elim

private theorem attachedPrefix {a b : ValidArray} (cols : Nat → Nat) (limit : Nat)
    (parents : ∀ i < limit, ∀ r, parent r b.raw i = parent r a.raw i)
    {site rs addr} (room : site < limit) (old : Attached a cols site rs addr) :
    Attached b cols site rs addr := by
  have ancestry (r x y : Nat) (fits : x < limit) (edge : isAncestor a.raw r y x = true) :
      isAncestor b.raw r y x = true := by
    induction x using Nat.strongRecOn with
    | ind x ih =>
      cases link : parent r a.raw x with
      | none => simp [isAncestor_eq_false_of_parent_none link] at edge
      | some v =>
        apply (isAncestor_iff_of_parent_some ((parents x fits r).trans link)).2
        rcases (isAncestor_iff_of_parent_some link).1 edge with eq | deeper
        · exact .inl eq
        · exact .inr (ih v (parent_some_lt link) (Nat.lt_trans (parent_some_lt link) fits) deeper)
  obtain ⟨path,rfl,z,found,label⟩ := old
  induction path generalizing site with
  | nil => exact ⟨List.nil,rfl,z,found,label⟩
  | cons head tail ih =>
    obtain ⟨r,tag⟩ := head
    cases link : ancestorAt a r site tag with
    | none => simp [follow,link] at found
    | some y =>
      have edge : isAncestor a.raw r y site = true := by
        simpa [isAncestor] using List.mem_of_find?_eq_some link
      have moved := ancestry r site y room edge
      obtain ⟨tag',_,atBinder,_,_⟩ := ancestor_entries_lt moved
      obtain ⟨rest,rows,target,hit,value⟩ := ih (Nat.lt_trans (isAncestor_lt edge) room)
        (by simpa [follow,link] using found)
      exact ⟨(r,tag')::rest,congrArg (r :: ·) rows,target,by simpa [follow,ancestorAt_eq moved atBinder] using hit,value⟩

/-- Only the marker's position is tracked by the transition. The row paths
and payload addresses are external to the move and can be chosen afterwards. -/
inductive MarkerMove : GeneratedArray → (Nat → Nat) → Nat →
    GeneratedArray → (Nat → Nat) → Nat → Prop where
  | copy {a : GeneratedArray} (c : ExpansionContext a.val) (cols) (s : Slot c) {j d : Nat}
      (inside : j ≤ d+2) :
      MarkerMove a cols (place c 0 s) (reload a d) (copyColumns c cols) (place c j s)
  | resize {a b : GeneratedArray} (cols) {x n : Nat} (positive : 0 < n)
      (room : x < a.val.raw.length-n) (eq : b.val = zeroIterate n a.val) :
      MarkerMove a cols x b cols x

theorem MarkerMove.protect {a b cols labels x y} (step : MarkerMove a cols x b labels y) :
    GeneratedStrictDescent b a ∧ ∀ rows addr, Attached a.val cols x rows addr →
      Attached b.val labels y rows addr := by
  cases step with
  | copy c cols s inside =>
    exact ⟨.single (Item1OpenRowInvocation.invoke c _).1,fun _ _ => attachedCopy c cols s inside⟩
  | @resize a b cols n positive room eq =>
    have fits : n ≤ a.val.raw.length := by omega
    refine ⟨RepresentationDescentSystem.generatedStrictDescent_of_strictDescent a.property
      (eq ▸ zeroIterate_strictDescent positive fits),?_⟩
    intro rows addr
    apply attachedPrefix cols (a.val.raw.length-n) _ room
    intro i bound r
    rw [eq,raw_zeroIterate,trimmedParents]
    apply parent_eq_of_entry?_eq_below
    · simp; omega
    · omega
    · intro k hi row
      simp only [entry?,List.getElem?_take_of_lt (show k < a.val.raw.length-n by omega)]

end Item1OpenWitnessEdges
