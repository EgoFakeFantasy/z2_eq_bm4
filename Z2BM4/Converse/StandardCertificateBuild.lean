import Z2BM4.Converse.StandardCertificateTrace

/-! Assembling a proof table. A rule can use any fact previously present,
including a fact contributed by an independently checked subderivation. -/
namespace Z2BM4.StandardCertificateTrace

abbrev LocalRule := (Nat → Prop) → Nat → Prop

def MonotoneRule (R : LocalRule) :=
  ∀ {P Q : Nat → Prop}, (∀ x, P x → Q x) → ∀ {v}, R P v → R Q v

inductive Built (R : LocalRule) : List Nat → Prop where
  | nil : Built R []
  | snoc {xs v} : Built R xs → R (· ∈ xs) v → Built R (xs ++ [v])

theorem Built.append {R : LocalRule} (mono : MonotoneRule R) {xs ys} (x : Built R xs) (y : Built R ys) :
    Built R (xs ++ ys) := by
  induction y with
  | nil => simpa using x
  | @snoc us v _ hv ih =>
    rw [← List.append_assoc]
    exact .snoc ih (mono (fun _ h => List.mem_append_right xs h) hv)

/-- Finitely many earlier lines suffice for the assertion, also when
further lines are added by another branch. -/
def Available (R : LocalRule) (G : (Nat → Prop) → Prop) :=
  ∃ xs, Built R xs ∧ ∀ P : Nat → Prop, (∀ u ∈ xs, P u) → G P

namespace Available
variable {R : LocalRule} {F G : (Nat → Prop) → Prop}

theorem pure (goal : ∀ P, G P) : Available R G :=
  ⟨[],.nil,fun P _ => goal P⟩

theorem map (f : ∀ P, F P → G P) (g : Available R F) : Available R G := by
  obtain ⟨xs,b,h⟩ := g
  exact ⟨xs,b,fun P inc => f P (h P inc)⟩

theorem both (mono : MonotoneRule R) (f : Available R F) (g : Available R G) :
    Available R (fun P => F P ∧ G P) := by
  obtain ⟨xs,bx,hx⟩ := f
  obtain ⟨ys,by',hy⟩ := g
  exact ⟨xs++ys,bx.append mono by',fun P inc =>
    ⟨hx _ (fun v hv => inc v (List.mem_append_left _ hv)),hy _ (fun v hv => inc v (List.mem_append_right _ hv))⟩⟩

theorem family (mono : MonotoneRule R) {n : Nat} {G : Fin n → (Nat → Prop) → Prop}
    (goals : ∀ i, Available R (G i)) : Available R (fun P => ∀ i, G i P) := by
  induction n with
  | zero => exact pure (fun _ i => Fin.elim0 i)
  | succ n ih =>
    have init := ih (G := fun i => G i.castSucc) (fun i => goals i.castSucc)
    apply map _ (both mono init (goals (Fin.last n)))
    intro P ⟨left,right⟩
    exact Fin.lastCases right left

theorem issue {v : Nat} (proof : Available R (fun P => R P v)) : Available R (fun P => P v) := by
  obtain ⟨xs,b,h⟩ := proof
  exact ⟨xs++[v],.snoc b (h (· ∈ xs) (fun _ h => h)),fun P inc => inc _ (List.mem_append_right _ (List.mem_singleton_self _))⟩

end Available

theorem Built.atIndex {R : LocalRule} (mono : MonotoneRule R) {xs} (b : Built R xs)
    (i : Nat) (hi : i<xs.length) :
    R (fun v => ∃ j : Fin xs.length, j.val < i ∧ xs[j.val]=v) xs[i] := by
  induction b with
  | nil => exact (Nat.not_lt_zero _ hi).elim
  | @snoc ys y before checked ih =>
    by_cases h : i<ys.length
    · rw [List.getElem_append_left h]
      exact mono (fun v ⟨j,hj,eq⟩ =>
        ⟨⟨j.val,by simp; omega⟩,hj,(List.getElem_append_left j.isLt).trans eq⟩) (ih h)
    · have ie : i = ys.length := by simp at hi; omega
      subst i
      rw [List.getElem_append_right (Nat.le_refl _)]
      simp only [Nat.sub_self,List.getElem_cons_zero]
      apply mono _ checked
      intro v hv
      obtain ⟨j,hj,eq⟩ := List.mem_iff_getElem.mp hv
      exact ⟨⟨j,by simp; omega⟩,hj,(List.getElem_append_left hj).trans eq⟩

end Z2BM4.StandardCertificateTrace
