module
public import Init

public section

/-! Finite positive diagrams for a fixed row bound.

A copy maps a finite tuple below one endpoint to a tuple below another.
It fixes the selected parameters and preserves the order, the row edges
inside the tuple, and the lower-row edges to the endpoint. The relations
are defined by recursion on the right endpoint and then on the row.
This module works over an arbitrary well-order of labels. -/
namespace Z2BM4.RowReflection

universe u
variable {L : Type u}
abbrev Rows (L : Type u) := Nat → L → L → Prop

structure Copy (lt : L → L → Prop) (height level : Nat)
    (inside : Rows L) (source target : Nat → L → Prop)
    {n : Nat} (original image : Fin n → L) (fixed : Fin n → Prop) (a : L) : Prop where
  below : ∀ i, lt (image i) a
  fixes : ∀ i, fixed i → image i = original i
  order : ∀ i j, lt (original i) (original j) → lt (image i) (image j)
  edges : ∀ l, l < height → ∀ i j, inside l (original i) (original j) → inside l (image i) (image j)
  boundary : ∀ l, l < level → ∀ i, source l (original i) → target l (image i)

@[expose] def Reflects (lt : L → L → Prop) (height level : Nat) (inside : Rows L)
    (source target : Nat → L → Prop) (a b : L) : Prop :=
  ∀ n (f : Fin n → L) (fixed : Fin n → Prop),
    (∀ i, lt (f i) b) → (∀ i, fixed i → lt (f i) a) →
    ∃ g, Copy lt height level inside source target f g fixed a

private abbrev Earlier (lt : L → L → Prop) := Prod.Lex lt Nat.lt

private def atStage (lt : L → L → Prop) (height : Nat) (p : L × Nat)
    (prev : ∀ q, Earlier lt q p → L → Prop) (a : L) : Prop :=
  lt a p.1 ∧ p.2 < height ∧
    Reflects lt height p.2
      (fun l x y => ∃ h : lt y p.1, prev (y,l) (.left _ _ h) x)
      (fun l x => ∃ h : l < p.2, prev (p.1,l) (.right _ h) x)
      (fun l x => ∃ h : lt a p.1, prev (a,l) (.left _ _ h) x) a p.1

noncomputable def row (lt : L → L → Prop) (wf : WellFounded lt) (height : Nat) : Rows L :=
  let order : WellFounded (Earlier lt) :=
    (Prod.lex (⟨lt,wf⟩ : WellFoundedRelation L) Nat.lt_wfRel).wf
  fun l a b => order.fix (C := fun _ => L → Prop) (atStage lt height) (b,l) a

private theorem unfoldRow (lt : L → L → Prop) (wf : WellFounded lt) (height k : Nat) (a b : L) :
    row lt wf height k a b ↔ lt a b ∧ k < height ∧
      Reflects lt height k
        (fun l x y => lt y b ∧ row lt wf height l x y)
        (fun l x => l < k ∧ row lt wf height l x b)
        (fun l x => lt a b ∧ row lt wf height l x a) a b := by
  unfold row
  rw [WellFounded.fix_eq]
  simp only [atStage, exists_prop]

/-- The equation in terms of the actual row relations. It specifies exactly which
edges a subsequent copy must transport. -/
theorem row_iff (lt : L → L → Prop) (wf : WellFounded lt)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) (height k : Nat) (a b : L) :
    row lt wf height k a b ↔ lt a b ∧ k < height ∧ Reflects lt height k (row lt wf height)
      (fun l x => row lt wf height l x b) (fun l x => row lt wf height l x a) a b := by
  rw [unfoldRow]
  apply and_congr_right
  intro ab
  apply and_congr_right
  intro _
  constructor
  · intro h n f pinned fb pa
    obtain ⟨g,c⟩ := h n f pinned fb pa
    exact ⟨g,c.below,c.fixes,c.order,fun l hl i j e => (c.edges l hl i j ⟨fb j,e⟩).2,
      fun l hl i e => (c.boundary l hl i ⟨hl,e⟩).2⟩
  · intro h n f pinned fb pa
    obtain ⟨g,c⟩ := h n f pinned fb pa
    exact ⟨g,c.below,c.fixes,c.order,fun l hl i j e => ⟨trans (c.below j) ab,c.edges l hl i j e.2⟩,
      fun l hl i e => ⟨ab,c.boundary l hl i e.2⟩⟩

/-- Two reflections at the same row compose. The second copy fixes the same
parameter indices, including parameters passed through the first copy. -/
theorem transitive (lt : L → L → Prop) (wf : WellFounded lt)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) {h k : Nat} {a b c : L}
    (ab : row lt wf h k a b) (bc : row lt wf h k b c) : row lt wf h k a c := by
  obtain ⟨alt,bound,left⟩ := (row_iff lt wf trans h k a b).mp ab
  obtain ⟨blt,_,right⟩ := (row_iff lt wf trans h k b c).mp bc
  refine (row_iff lt wf trans h k a c).mpr ⟨trans alt blt,bound,?_⟩
  intro n f pinned fc pa
  obtain ⟨g,c₁⟩ := right n f pinned fc (fun i hi => trans (pa i hi) alt)
  obtain ⟨t,c₂⟩ := left n g pinned c₁.below (fun i hi => (c₁.fixes i hi).symm ▸ pa i hi)
  exact ⟨t,c₂.below,fun i hi => (c₂.fixes i hi).trans (c₁.fixes i hi),
    fun i j e => c₂.order i j (c₁.order i j e),
    fun l hl i j e => c₂.edges l hl i j (c₁.edges l hl i j e),
    fun l hl i e => c₂.boundary l hl i (c₁.boundary l hl i e)⟩


/-- A cut is closed under finite positive diagrams in the ambient interval.
Both boundary tests refer to the *same* endpoint b. This is an ordinary
closure condition for one relational structure with h binary and h unary
predicates. It does not ask for a row relation to the cut itself. -/
@[expose] def ClosedCut (lt : L → L → Prop) (wf : WellFounded lt) (h : Nat) (a b : L) : Prop :=
  let r := row lt wf h
  lt a b ∧ Reflects lt h h r (fun l x => r l x b) (fun l x => r l x b) a b

/-- At a closed cut the unary predicates computed internally agree with their
ambient interpretations. In the upward direction, first copy below a and then
below x. The smaller-row induction hypothesis transports the boundary tests
between the two copies. -/
theorem agreement (lt : L → L → Prop) (wf : WellFounded lt)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) {h : Nat} {a b : L}
    (cut : ClosedCut lt wf h a b) (k : Nat) :
    ∀ x, lt x a → (row lt wf h k x a ↔ row lt wf h k x b) := by
  obtain ⟨ab,hull⟩ := cut
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro x xa
    rw [row_iff lt wf trans h k x a,row_iff lt wf trans h k x b]
    constructor
    · rintro ⟨_,kh,small⟩
      refine ⟨trans xa ab,kh,?_⟩
      intro n f pinned fb px
      obtain ⟨g,c₁⟩ := hull n f pinned fb (fun i hi => trans (px i hi) xa)
      obtain ⟨t,c₂⟩ := small n g pinned c₁.below (fun i hi => (c₁.fixes i hi).symm ▸ px i hi)
      refine ⟨t,c₂.below,fun i hi => (c₂.fixes i hi).trans (c₁.fixes i hi),
        fun i j e => c₂.order i j (c₁.order i j e),
        fun l hl i j e => c₂.edges l hl i j (c₁.edges l hl i j e),?_⟩
      intro l lk i e
      exact c₂.boundary l lk i ((ih l lk _ (c₁.below i)).mpr
        (c₁.boundary l (Nat.lt_trans lk kh) i e))
    · rintro ⟨_,kh,large⟩
      refine ⟨xa,kh,?_⟩
      intro n f pinned fa px
      obtain ⟨g,c⟩ := large n f pinned (fun i => trans (fa i) ab) px
      exact ⟨g,c.below,c.fixes,c.order,c.edges,
        fun l lk i e => c.boundary l lk i ((ih l lk _ (fa i)).mp e)⟩

/-- One closed cut gives the two labels of a seed simultaneously at every
row below h. -/
theorem seedRows (lt : L → L → Prop) (wf : WellFounded lt)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) {h : Nat} {a b : L}
    (cut : ClosedCut lt wf h a b) {k : Nat} (kh : k < h) : row lt wf h k a b := by
  refine (row_iff lt wf trans h k a b).mpr ⟨cut.1,kh,?_⟩
  intro n f pinned fb pa
  obtain ⟨g,c⟩ := cut.2 n f pinned fb pa
  exact ⟨g,c.below,c.fixes,c.order,c.edges,fun l lk i e =>
    (agreement lt wf trans cut l _ (c.below i)).mpr (c.boundary l (Nat.lt_trans lk kh) i e)⟩

/-- The cut point can serve as the upper column of the seed. Copy its singleton
diagram below the cut and retain every row's edge to the ambient endpoint. -/
theorem seedBelowCut (lt : L → L → Prop) (wf : WellFounded lt)
    (trans : ∀ {a b c}, lt a b → lt b c → lt a c) {h : Nat} {a b : L}
    (cut : ClosedCut lt wf h a b) : ∃ p, lt p a ∧ ∀ k, k < h → row lt wf h k p a := by
  obtain ⟨g,c⟩ := cut.2 1 (fun _ => a) (fun _ => False) (fun _ => cut.1)
    (fun _ impossible => impossible.elim)
  refine ⟨g 0,c.below 0,?_⟩
  intro k kh
  exact (agreement lt wf trans cut k (g 0) (c.below 0)).mpr
    (c.boundary k kh 0 (seedRows lt wf trans cut kh))

end Z2BM4.RowReflection
