import Z2BM4.Source.Foundation.BMS.WellFoundedness

namespace Item1

open YesMetaZFC.BMS

/-- Following the listed indices makes only strict steps and ends at `target`. -/
def Run (root : ValidArray) : List Nat → ValidArray → Prop
  | [], target => root = target
  | i :: rest, target => root.expand i ≠ root ∧ Run (root.expand i) rest target

theorem run_append {root middle target : ValidArray} {p q : List Nat}
    (hp : Run root p middle) (hq : Run middle q target) : Run root (p ++ q) target := by
  induction p generalizing root with
  | nil => exact (show root = middle from hp) ▸ hq
  | cons i p ih => exact ⟨hp.1, ih hp.2⟩

theorem run_deterministic {root a b : ValidArray} {p : List Nat}
    (ha : Run root p a) (hb : Run root p b) : a = b := by
  induction p generalizing root with
  | nil => exact (show root = a from ha).symm.trans hb
  | cons i p ih => exact ih ha.2 hb.2

theorem run_of_descent {a b : ValidArray} (h : StrictDescent a b) :
    ∃ p, p ≠ [] ∧ Run b p a := by
  induction h with
  | single step =>
    obtain ⟨⟨i, rfl⟩, hne⟩ := step
    exact ⟨[i], by simp, hne, rfl⟩
  | tail prior step ih =>
    obtain ⟨⟨i, rfl⟩, hne⟩ := step
    obtain ⟨p, _, hp⟩ := ih
    exact ⟨p ++ [i], by simp, run_append hp (q := [i]) ⟨hne, rfl⟩⟩

/-- The endpoints of strict seed paths cover every generated matrix. An equal
expansion in a generation history can simply be skipped. -/
theorem reachable_from_seed {a : ValidArray} (ha : Generated a) :
    ∃ h p, Run (validSeed h) p a := by
  induction ha with
  | seed h => exact ⟨h, [], rfl⟩
  | @expand a _ i ih =>
    obtain ⟨h, p, hp⟩ := ih
    by_cases heq : a.expand i = a
    · exact ⟨h, p, by simpa only [heq] using hp⟩
    · exact ⟨h, p ++ [i], run_append hp (q := [i]) ⟨heq, rfl⟩⟩

/-- Kleene–Brouwer comparison on chronological addresses. -/
def Before : List Nat → List Nat → Prop
  | [], _ => False
  | _ :: _, [] => True
  | i :: p, j :: q => i < j ∨ (i = j ∧ Before p q)

private theorem before_trans {p q r : List Nat} (hpq : Before p q) (hqr : Before q r) :
    Before p r := by
  induction p generalizing q r with
  | nil => exact False.elim hpq
  | cons i p ih =>
    cases q with
    | nil => exact False.elim hqr
    | cons j q =>
      cases r with
      | nil => trivial
      | cons k r =>
        rcases hpq with hij | ⟨rfl, hpq⟩ <;> rcases hqr with hjk | ⟨rfl, hqr⟩
        · exact Or.inl (Nat.lt_trans hij hjk)
        · exact Or.inl hij
        · exact Or.inl hjk
        · exact Or.inr ⟨rfl, ih hpq hqr⟩

private theorem before_irrefl (p : List Nat) : ¬ Before p p := by
  induction p with
  | nil => exact id
  | cons i p ih => exact fun h => h.elim (Nat.lt_irrefl i) (fun heq => ih heq.2)

private theorem before_total (p q : List Nat) : p = q ∨ Before p q ∨ Before q p := by
  induction p generalizing q with
  | nil => cases q <;> simp [Before]
  | cons i p ih =>
    cases q with
    | nil => exact Or.inr (Or.inl trivial)
    | cons j q =>
      rcases Nat.lt_trichotomy i j with h | rfl | h
      · exact Or.inr (Or.inl (Or.inl h))
      · rcases ih q with rfl | h | h
        · exact Or.inl rfl
        · exact Or.inr (Or.inl (Or.inr ⟨rfl, h⟩))
        · exact Or.inr (Or.inr (Or.inr ⟨rfl, h⟩))
      · exact Or.inr (Or.inr (Or.inl h))

private theorem extension_before (p : List Nat) {q : List Nat} (hne : q ≠ []) :
    Before (p ++ q) p := by
  induction p with
  | nil => cases q <;> simp_all [Before]
  | cons i p ih => exact Or.inr ⟨rfl, ih⟩

private theorem least_index {P : Nat → Prop} (hex : ∃ i, P i) :
    ∃ i, P i ∧ ∀ j, P j → i ≤ j := by
  obtain ⟨i, hi⟩ := hex
  induction i using Nat.strongRecOn with
  | ind i ih =>
    by_cases h : ∃ j, j < i ∧ P j
    · obtain ⟨j, hji, hj⟩ := h
      exact ih j hji hj
    · exact ⟨i, hi, fun j hj => Nat.le_of_not_lt fun hji => h ⟨j, hji, hj⟩⟩

/-- Every nonempty family of valid addresses from an accessible matrix has a KB least member. -/
theorem least_address {root : ValidArray} (acc : Acc Step root) (P : List Nat → Prop)
    (valid : ∀ p, P p → ∃ a, Run root p a) (nonempty : ∃ p, P p) :
    ∃ p, P p ∧ ∀ q, P q → p = q ∨ Before p q := by
  induction acc generalizing P with
  | intro root _ ih =>
    by_cases occupied : ∃ i, ∃ rest, P (i :: rest)
    · obtain ⟨i, ⟨r, hr⟩, hleast⟩ := least_index occupied
      obtain ⟨_, hrun⟩ := valid _ hr
      have edge : Step (root.expand i) root := ⟨⟨i, rfl⟩, hrun.1⟩
      obtain ⟨tail, htail, least⟩ := ih _ edge (fun p => P (i :: p)) (by
        intro p hp
        obtain ⟨a, ha⟩ := valid _ hp
        exact ⟨a, ha.2⟩) ⟨r, hr⟩
      refine ⟨i :: tail, htail, ?_⟩
      intro q hq
      cases q with
      | nil => exact Or.inr trivial
      | cons j q =>
        have hij := hleast j ⟨q, hq⟩
        by_cases eq : i = j
        · subst j
          rcases least q hq with rfl | h
          · exact Or.inl rfl
          · exact Or.inr (Or.inr ⟨rfl, h⟩)
        · exact Or.inr (Or.inl (by omega))
    · have onlyNil : ∀ p, P p → p = [] := by
        intro p hp
        cases p with
        | nil => rfl
        | cons i p => exact False.elim (occupied ⟨i, p, hp⟩)
      obtain ⟨p, hp⟩ := nonempty
      exact ⟨p, hp, fun q hq => Or.inl ((onlyNil p hp).trans (onlyNil q hq).symm)⟩

abbrev Reachable (root : ValidArray) := {a : ValidArray // ∃ p, Run root p a}

abbrev Address (root : ValidArray) := {p : List Nat // ∃ a, Run root p a}

/-- The recursive comparison gives a linear well-order on the valid paths. -/
theorem address_wellOrder {root : ValidArray} (acc : Acc Step root) :
    StabilityFrame.StrictWellOrder (Address root) (fun p q => Before p.val q.val) := by
  let lt := fun p q : Address root => Before p.val q.val
  refine ⟨⟨?_⟩, fun h k => before_trans h k, ?_⟩
  · intro p
    apply Classical.byContradiction
    intro hbad
    let bad := fun r => ∃ w : Address root, w.val = r ∧ ¬ Acc lt w
    obtain ⟨r, ⟨w, rfl, hw⟩, least⟩ := least_address acc bad
      (by rintro _ ⟨w, rfl, _⟩; exact w.property) ⟨_, p, rfl, hbad⟩
    apply hw
    constructor
    intro v hv
    apply Classical.byContradiction
    intro hvbad
    rcases least v.val ⟨v, rfl, hvbad⟩ with heq | hwv
    · change Before v.val w.val at hv
      rw [heq] at hv
      exact before_irrefl v.val hv
    · exact before_irrefl v.val (before_trans hv hwv)
  · intro p q
    exact (before_total p.val q.val).imp_left Subtype.ext

/-- The seed segment embeds in the KB ordering of its strict expansion paths. -/
theorem segment_embedding {root : ValidArray} (acc : Acc Step root) :
    ∃ address : Reachable root → List Nat,
      (∀ a, Run root (address a) a.val) ∧
      (∀ a b, address a = address b → a = b) ∧
      ∀ a b, StrictDescent a.val b.val → Before (address a) (address b) := by
  classical
  have least (a : Reachable root) := least_address acc (fun p => Run root p a.val)
    (fun _ hp => ⟨_, hp⟩) a.property
  let addr (a : Reachable root) := Classical.choose (least a)
  have spec (a : Reachable root) := Classical.choose_spec (least a)
  refine ⟨addr, fun a => (spec a).1, ?_, ?_⟩
  · intro a b heq
    have ha : Run root (addr a) a.val := (spec a).1
    rw [heq] at ha
    exact Subtype.ext (run_deterministic ha (spec b).1)
  · intro a b h
    obtain ⟨p, hne, hp⟩ := run_of_descent h
    have hbefore := extension_before (addr b) hne
    rcases (spec a).2 _ (run_append (spec b).1 hp) with eq | earlier
    · change addr a = addr b ++ p at eq
      rw [eq]
      exact hbefore
    · exact before_trans earlier hbefore

end Item1
