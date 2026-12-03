import Z2BM4.Converse.OrdinaryReflection

/-! Ordinary row reflection and seed labels inside a coded well-order.
Tuples and copies have the model's own numerical widths and word codes.
The source and target boundary predicates are separate so the cut can keep
the same endpoint while a row step changes its endpoint. -/
namespace Z2BM4.SegmentRows
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S historyEntry indexBelow NT)
open DiagramColumns (Num Real member columnAt pairAt belowAt)
open OrdinalChart (Code IsWellOrder)
open GraphRow (EntryValue Tuple TupleBelow)
universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev Boundary (M : Structure.{0,0,0,u} sig) := Num M → Num M → Prop

def atEnd (H : Real M) (b : Num M) : Boundary M := fun k x => historyEntry H k x b

/-- A coded copy keeps the positive internal facts and the chosen boundary
facts. It also fixes all original coordinates strictly below its target. -/
def Copy (W : Code M) (H : Real M) (h k a n f g : Num M) (source target : Boundary M) : Prop :=
  Tuple n g ∧ ∀ i, indexBelow i n → ∀ x, EntryValue f i x → ∀ y, EntryValue g i y →
    W.lt y a ∧ (W.lt x a → y = x) ∧
    (∀ l, indexBelow l k → source l x → target l y) ∧
    ∀ j, indexBelow j n → ∀ u, EntryValue f j u → ∀ v, EntryValue g j v →
      (W.lt x u → W.lt y v) ∧ ∀ l, indexBelow l h → historyEntry H l x u → historyEntry H l y v

theorem Copy.bounds {W : Code M} {H : Real M} {h k a n f g : Num M} {s t : Boundary M}
    (c : Copy W H h k a n f g s t) (src : Tuple n f) : TupleBelow W.lt n g a := by
  refine ⟨c.1,?_⟩
  intro i hi y gy
  obtain ⟨x,fx,_⟩ := src i hi
  exact (c.2 i hi x fx y gy).1

/-- A smaller boundary vocabulary uses the same copy. Changes of endpoint
interpretation need only hold at the actual input and output positions. -/
theorem Copy.boundary {W : Code M} {H : Real M} {h k l a n f g : Num M} {s t s' t' : Boundary M}
    (c : Copy W H h k a n f g s t) (small : ∀ j, indexBelow j l → indexBelow j k)
    (src : ∀ j, indexBelow j l → ∀ i, indexBelow i n → ∀ x, EntryValue f i x → s' j x → s j x)
    (out : ∀ j, indexBelow j l → ∀ y, W.lt y a → t j y → t' j y) :
    Copy W H h l a n f g s' t' := by
  refine ⟨c.1,?_⟩
  intro i hi x fx y gy
  obtain ⟨ya,fix,edges,rest⟩ := c.2 i hi x fx y gy
  exact ⟨ya,fix,fun j jl edge => out j jl y ya (edges j (small j jl) (src j jl i hi x fx edge)),rest⟩

theorem Copy.compose {W : Code M} {H : Real M} {h k a b n f g v : Num M}
    {s t u : Boundary M} (wo : IsWellOrder W) (ab : W.lt a b)
    (first : Copy W H h k b n f g s t) (second : Copy W H h k a n g v t u) :
    Copy W H h k a n f v s u := by
  refine ⟨second.1,?_⟩
  intro i hi x fx z vz
  obtain ⟨y,gy,_⟩ := first.1 i hi
  obtain ⟨_,fix₁,bound₁,inside₁⟩ := first.2 i hi x fx y gy
  obtain ⟨za,fix₂,bound₂,inside₂⟩ := second.2 i hi y gy z vz
  refine ⟨za,fun xa => ?_,fun l lk edge => bound₂ l lk (bound₁ l lk edge),?_⟩
  · have yx := fix₁ (wo.trans xa ab)
    exact (fix₂ (yx.symm ▸ xa)).trans yx
  · intro j hj p fp q vq
    obtain ⟨w,gw,_⟩ := first.1 j hj
    obtain ⟨o₁,e₁⟩ := inside₁ j hj p fp w gw
    obtain ⟨o₂,e₂⟩ := inside₂ j hj w gw q vq
    exact ⟨fun xp => o₂ (o₁ xp),fun l lh edge => e₂ l lh (e₁ l lh edge)⟩

def Reflects (W : Code M) (H : Real M) (h k a b : Num M) (s t : Boundary M) : Prop :=
  ∀ n f, TupleBelow W.lt n f b → ∃ g, Copy W H h k a n f g s t

/-- Row reflection for the same word decoder used by the seed construction. -/
theorem reflection {W : Code M} (wo : IsWellOrder W) {H o : Real M} {h a b k : Num M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (bf : member b W.field) :
    historyEntry H k a b ↔ W.lt a b ∧ indexBelow k h ∧ Reflects W H h k a b (atEnd H b) (atEnd H a) :=
  OrdinaryReflection.row_iff wo order rows b bf k a

theorem transitive {W : Code M} (wo : IsWellOrder W) {H o : Real M} {h k a b c : Num M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (bf : member b W.field) (cf : member c W.field)
    (ab : historyEntry H k a b) (bc : historyEntry H k b c) : historyEntry H k a c := by
  obtain ⟨alt,kh,small⟩ := (reflection wo order rows bf).mp ab
  obtain ⟨blt,_,big⟩ := (reflection wo order rows cf).mp bc
  refine (reflection wo order rows cf).mpr ⟨wo.trans alt blt,kh,?_⟩
  intro n f fc
  obtain ⟨g,first⟩ := big n f fc
  obtain ⟨v,second⟩ := small n g (first.bounds fc.1)
  exact ⟨v,first.compose wo alt second⟩

theorem lower (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W) {H o : Real M} {h k l a b : Num M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (bf : member b W.field)
    (edge : historyEntry H k a b) (lk : indexBelow l k) : historyEntry H l a b := by
  obtain ⟨ab,kh,copy⟩ := (reflection wo order rows bf).mp edge
  refine (reflection wo order rows bf).mpr ⟨ab,DiagramPairing.below_trans hM lk kh,?_⟩
  intro n f src
  obtain ⟨g,c⟩ := copy n f src
  exact ⟨g,c.boundary (fun _ jl => DiagramPairing.below_trans hM jl lk)
    (fun _ _ _ _ _ _ e => e) (fun _ _ _ _ e => e)⟩

/-- The upper endpoint supplies the boundary tests on both sides of a cut. -/
def ClosedCut (W : Code M) (H : Real M) (h a b : Num M) : Prop :=
  W.lt a b ∧ Reflects W H h h a b (atEnd H b) (atEnd H b)

def singleton (a : Num M) : Num M :=
  FiniteDiagramCode.cons (DiagramColumns.pair (DiagramColumns.zero M) a) (DiagramColumns.zero M)

theorem singleton_read (hM : Theory.Models M Z2) (a i x : Num M) :
    EntryValue (singleton a) i x ↔ i = DiagramColumns.zero M ∧ x = a := by
  rw [GraphRow.EntryValue,singleton,FiniteDiagramCode.reads_cons hM]
  constructor
  · rintro (eq | no)
    · obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
      exact ⟨rfl,rfl⟩
    · exact (FiniteDiagramCode.reads_zero hM _ no).elim
  · rintro ⟨rfl,rfl⟩; exact .inl rfl

theorem singleton_tuple (hM : Theory.Models M Z2) (a : Num M) :
    Tuple (DiagramColumns.succ (DiagramColumns.zero M)) (singleton a) := by
  intro i hi
  have iz := ((DiagramColumns.below_succ hM i _).mp hi).resolve_left (DiagramColumns.below_zero hM i)
  exact ⟨a,(singleton_read hM a i a).mpr ⟨iz,rfl⟩,fun x hx => ((singleton_read hM a i x).mp hx).2⟩

private theorem agreementStep (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {H o : Real M} {h a b : Num M} (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (cut : ClosedCut W H h a b) (k : Num M)
    (earlier : ∀ l, indexBelow l k → ∀ y, W.lt y a → (historyEntry H l y a ↔ historyEntry H l y b))
    (x : Num M) (xa : W.lt x a) : historyEntry H k x a ↔ historyEntry H k x b := by
  have ab := cut.1
  rw [reflection wo order rows xa.2.1,reflection wo order rows ab.2.1]
  constructor
  · rintro ⟨_,kh,small⟩
    refine ⟨wo.trans xa ab,kh,?_⟩
    intro n f fb
    obtain ⟨g,hull⟩ := cut.2 n f fb
    obtain ⟨v,last⟩ := small n g (hull.bounds fb.1)
    have step : Copy W H h k a n f g (atEnd H b) (atEnd H a) :=
      hull.boundary (fun _ lk => DiagramPairing.below_trans hM lk kh)
        (fun _ _ _ _ _ _ e => e) (fun l lk y ya e => (earlier l lk y ya).mpr e)
    exact ⟨v,step.compose wo xa last⟩
  · rintro ⟨_,kh,big⟩
    refine ⟨xa,kh,?_⟩
    intro n f fa
    obtain ⟨g,c⟩ := big n f ⟨fa.1,fun i hi y fy => wo.trans (fa.2 i hi y fy) ab⟩
    exact ⟨g,c.boundary (fun _ lk => lk)
      (fun l lk i hi y fy e => (earlier l lk y (fa.2 i hi y fy)).mp e)
      (fun _ _ _ _ e => e)⟩

private def discrepancy : OpenFormula sig [N,N,N,S,S,S] :=
  let k : NT [N] [N,N,N,S,S,S] := .fvar .here
  let a : NT [N] [N,N,N,S,S,S] := .fvar (.there .here)
  let b : NT [N] [N,N,N,S,S,S] := .fvar (.there (.there .here))
  let H : DiagramFormula.ST [N] [N,N,N,S,S,S] := .fvar (.there (.there (.there .here)))
  let field : DiagramFormula.ST [N] [N,N,N,S,S,S] := .fvar (.there (.there (.there (.there .here))))
  let order : DiagramFormula.ST [N] [N,N,N,S,S,S] := .fvar (.there (.there (.there (.there (.there .here)))))
  let x : NT [N] [N,N,N,S,S,S] := .bvar .here
  .existsE N <| .conj (OrdinalChart.ltAt field order x a)
    (.neg (.iff (columnAt H k (pairAt x a)) (columnAt H k (pairAt x b))))

/-- Agreement at the two endpoints, by taking the first internal row of
disagreement. This works for nonstandard row numbers as well. -/
theorem agreement (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {H o : Real M} {h a b : Num M} (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (cut : ClosedCut W H h a b) :
    ∀ k x, W.lt x a → (historyEntry H k x a ↔ historyEntry H k x b) := by
  let η := (((((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree
    (sort := S) W.field).pushFree (sort := S) H).pushFree (sort := N) b).pushFree (sort := N) a
  obtain ⟨D,read⟩ := DiagramColumns.comprehension_read discrepancy (hM _ (.comprehension _)) η
  have spec k : member k D ↔ ∃ x, W.lt x a ∧ ¬(historyEntry H k x a ↔ historyEntry H k x b) := by
    apply (read k).trans
    simp only [discrepancy,Formula.satisfies,OrdinalChart.lt_read,DiagramColumns.column_read]
    rfl
  intro k x xa
  apply Classical.byContradiction
  intro failed
  obtain ⟨j,yj,first⟩ := DiagramRecursion.numberMinimum hM D ⟨k,(spec k).mpr ⟨x,xa,failed⟩⟩
  obtain ⟨y,ya,unequal⟩ := (spec j).mp yj
  exact unequal (agreementStep hM wo order rows cut j (fun l lj v va =>
    Classical.byContradiction (fun different => first l lj ((spec l).mpr ⟨v,va,different⟩))) y ya)

theorem seedRows (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {H o : Real M} {h a b : Num M} (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (cut : ClosedCut W H h a b) :
    ∀ k, indexBelow k h → historyEntry H k a b := by
  intro k kh
  refine (reflection wo order rows cut.1.2.1).mpr ⟨cut.1,kh,?_⟩
  intro n f src
  obtain ⟨g,c⟩ := cut.2 n f src
  exact ⟨g,c.boundary (fun _ lk => DiagramPairing.below_trans hM lk kh)
    (fun _ _ _ _ _ _ edge => edge)
    (fun l _ y ya edge => (agreement hM wo order rows cut l y ya).mpr edge)⟩

/-- The two labels needed for the height-h seed are actual field positions
of the model's own well-order. The upper label is a, strictly below b. -/
theorem seedBelowCut (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {H o : Real M} {h a b : Num M} (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (cut : ClosedCut W H h a b) :
    ∃ p, W.lt p a ∧ ∀ k, indexBelow k h → historyEntry H k p a := by
  let zero := DiagramColumns.zero M
  let one := DiagramColumns.succ zero
  have atZero : indexBelow zero one := (DiagramColumns.below_succ hM zero zero).mpr (.inr rfl)
  have src : TupleBelow W.lt one (singleton a) b :=
    ⟨singleton_tuple hM a,fun i _ x fx => ((singleton_read hM a i x).mp fx).2 ▸ cut.1⟩
  obtain ⟨g,c⟩ := cut.2 one (singleton a) src
  obtain ⟨p,gp,_⟩ := c.1 zero atZero
  have image := c.2 zero atZero a ((singleton_read hM a zero a).mpr ⟨rfl,rfl⟩) p gp
  exact ⟨p,image.1,fun k kh => (agreement hM wo order rows cut k p image.1).mpr
    (image.2.2.1 k kh (seedRows hM wo order rows cut k kh))⟩

end Z2BM4.SegmentRows
