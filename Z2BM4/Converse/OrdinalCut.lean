module
public import Z2BM4.Converse.RowReflection
public import Mathlib.SetTheory.Ordinal.Family

public section

/-! An external model of the closed-cut condition. For a fixed tuple length,
record its finite diagram and the parameters it must fix. Below any one ordinal
there are only a small set of these descriptions. Bounding one realization of
each description and iterating that bound gives a cut closed under copies.
The ordinals in this module are those of the Lean metatheory. -/
namespace Z2BM4.RowReflection

universe u

/-- Only the parameter coordinates range over labels. The other fields record
the order and the positive row facts required of the tuple. -/
private structure Shape (α : Type u) (h n : Nat) where
  param : Fin n → Option α
  order : Fin n → Fin n → Prop
  edge : Fin h → Fin n → Fin n → Prop
  boundary : Fin h → Fin n → Prop

variable (e : Rows Ordinal.{u}) (t : Nat → Ordinal.{u} → Prop)

private def Realizes {h n : Nat} {a : Ordinal.{u}} (s : Shape a.ToType h n)
    (f : Fin n → Ordinal.{u}) : Prop :=
  (∀ i v, s.param i = some v → f i = v.toOrd.val) ∧
  (∀ i j, s.order i j → f i < f j) ∧
  (∀ k i j, s.edge k i j → e k (f i) (f j)) ∧
  (∀ k i, s.boundary k i → t k (f i))

private noncomputable def sample {h n : Nat} {a : Ordinal.{u}} (s : Shape a.ToType h n) : Fin n → Ordinal.{u} :=
  open Classical in
  if yes : ∃ f, Realizes e t s f then choose yes else fun _ => 0

private theorem sample_spec {h n : Nat} {a : Ordinal.{u}} {s : Shape a.ToType h n}
    (yes : ∃ f, Realizes e t s f) : Realizes e t s (sample e t s) := by
  simp only [sample, dif_pos yes]
  exact Classical.choose_spec yes

private abbrev Entry (a : Ordinal.{u}) (h : Nat) := Σ n : Nat, Shape a.ToType h n × Fin n

private noncomputable def ceiling (a : Ordinal.{u}) (h : Nat) : Ordinal.{u} :=
  ⨆ p : Entry a h, sample e t p.2.1 p.2.2 + 1

private theorem copyBelow (a : Ordinal.{u}) (h n : Nat) (f : Fin n → Ordinal.{u}) (fixed : Fin n → Prop)
    (below : ∀ i, fixed i → f i < a) :
    ∃ g, Copy (· < ·) h h e t t f g fixed (ceiling e t a h) := by
  classical
  let s : Shape a.ToType h n := {
    param := fun i => if hi : fixed i then some (.mk ⟨f i,below i hi⟩) else none
    order := fun i j => f i < f j
    edge := fun l i j => e l (f i) (f j)
    boundary := fun l i => t l (f i) }
  have actual : Realizes e t s f := by
    refine ⟨?_,fun _ _ => id,fun _ _ _ => id,fun _ _ => id⟩
    intro i v eq
    by_cases hi : fixed i
    · simp only [s, dif_pos hi, Option.some.injEq] at eq
      subst v
      simp
    · simp [s, hi] at eq
  obtain ⟨params,order,edges,boundary⟩ := sample_spec e t ⟨f,actual⟩
  refine ⟨sample e t s,?_,?_,order,fun l hl => edges ⟨l,hl⟩,fun l hl => boundary ⟨l,hl⟩⟩
  · intro i
    exact Ordinal.lt_iSup_add_one (fun p : Entry a h => sample e t p.2.1 p.2.2) ⟨n,s,i⟩
  · intro i hi
    simpa using params i (.mk ⟨f i,below i hi⟩) (by simp [s,hi])

/-- Every starting ordinal has a larger cut closed under all prescribed finite
diagrams, including the boundary predicates. -/
theorem existsOrdinalCut (h : Nat) (start : Ordinal.{u}) :
    ∃ a : Ordinal.{u}, start < a ∧ ∀ n (f : Fin n → Ordinal.{u}) (fixed : Fin n → Prop),
      (∀ i, fixed i → f i < a) → ∃ g, Copy (· < ·) h h e t t f g fixed a := by
  classical
  let seq : Nat → Ordinal.{u} := Nat.rec (start+1) (fun _ a => max a (ceiling e t a h) + 1)
  have next (m : Nat) : seq m ≤ seq (m+1) :=
    (le_max_left _ _).trans (le_of_lt (Order.lt_succ _))
  have mono := monotone_nat_of_le_succ next
  refine ⟨⨆ m, seq m,(Order.lt_succ start).trans_le (Ordinal.le_iSup seq 0),?_⟩
  intro n f fixed below
  have bounds (i : Fin n) : ∃ m, fixed i → f i < seq m := by
    by_cases hi : fixed i
    · obtain ⟨m,hm⟩ := Ordinal.lt_iSup_iff.mp (below i hi)
      exact ⟨m,fun _ => hm⟩
    · exact ⟨0,fun yes => (hi yes).elim⟩
  choose m hm using bounds
  let N := Finset.univ.sup m
  obtain ⟨g,c⟩ := copyBelow e t (seq N) h n f fixed
    (fun i hi => (hm i hi).trans_le (mono (Finset.le_sup (Finset.mem_univ i))))
  have room : ceiling e t (seq N) h ≤ seq (N+1) :=
    (le_max_right _ _).trans (le_of_lt (Order.lt_succ _))
  exact ⟨g,{c with below := fun i => (c.below i).trans_le (room.trans (Ordinal.le_iSup seq (N+1)))}⟩


private abbrev Labels := WithTop Ordinal.{u}

private theorem closedBelowTop (h : Nat) (start : Ordinal.{u}) :
    ∃ a : Ordinal.{u}, start < a ∧ ClosedCut (· < ·) wellFounded_lt h (↑a : Labels) ⊤ := by
  let r := row (L := Labels) (· < ·) wellFounded_lt h
  obtain ⟨a,ha,hull⟩ := existsOrdinalCut (fun k x y => r k ↑x ↑y) (fun k x => r k ↑x ⊤) h start
  refine ⟨a,ha,WithTop.coe_lt_top _,?_⟩
  intro n f fixed fb pa
  let ord (i : Fin n) := (f i).untop (fb i).ne
  have eq (i : Fin n) : (↑(ord i) : Labels) = f i := WithTop.coe_untop _ _
  have pins (i : Fin n) (hi : fixed i) : ord i < a := by
    apply WithTop.coe_lt_coe.mp
    rw [eq]
    exact pa i hi
  obtain ⟨g,c⟩ := hull n ord fixed pins
  refine ⟨fun i => ↑(g i),fun i => WithTop.coe_lt_coe.mpr (c.below i),
    fun i hi => (congrArg (fun o : Ordinal => (↑o : Labels)) (c.fixes i hi)).trans (eq i),?_,?_,?_⟩
  · intro i j old
    exact WithTop.coe_lt_coe.mpr (c.order i j (WithTop.coe_lt_coe.mp ((eq i).symm ▸ (eq j).symm ▸ old)))
  · intro l hl i j old
    exact c.edges l hl i j ((eq i).symm ▸ (eq j).symm ▸ old)
  · intro l hl i old
    exact c.boundary l hl i ((eq i).symm ▸ old)

/-- Actual ordinal labels for a seed of any prescribed height. The upper
endpoint is itself an ordinal, leaving a further label above it. -/
theorem ordinalSeed (h : Nat) :
    ∃ a b c : WithTop Ordinal.{u}, a < b ∧ b < c ∧
      ∀ k, k < h → row (· < ·) wellFounded_lt h k a b := by
  obtain ⟨a,_,cut⟩ := closedBelowTop h (0 : Ordinal.{u})
  obtain ⟨p,hp,rows⟩ := seedBelowCut _ wellFounded_lt (fun xy yz => lt_trans xy yz) cut
  exact ⟨p,↑a,⊤,hp,WithTop.coe_lt_top _,rows⟩

end Z2BM4.RowReflection
