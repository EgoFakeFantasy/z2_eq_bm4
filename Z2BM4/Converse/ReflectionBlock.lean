import Z2BM4.Converse.SegmentRows

/-! A reflection input for BM4 keeps a lower prefix of labels and replaces
an upper block by a block of the same width. Both widths and every label
belong to the model. The image block is one numerical word. -/
namespace Z2BM4.ReflectionBlock
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT historyEntry)
open DiagramColumns (Num Real below column member)
open DiagramPairing (add)
open OrdinalChart (Code IsWellOrder)
open GraphRow (Tuple TupleBelow EntryValue)
universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev bv {B F : SortContext sig} {s} (x : Variable B s) : Term sig B F s := .bvar x
private abbrev fv {B F : SortContext sig} {s} (x : Variable F s) : Term sig B F s := .fvar x
private abbrev sum (i j : NT B F) : NT B F := Term.app (σ := sig) Func.add (.cons i (.cons j .nil))

private theorem leftIndex (hM : Theory.Models M Z2) {i w : Num M} (z : Num M) (hi : below i w) :
    below i (add w z) := (DiagramPairing.split_add hM i w z).mpr (.inl hi)

private theorem rightIndex (hM : Theory.Models M Z2) (w : Num M) {j z : Num M} (hj : below j z) :
    below (add w j) (add w z) := (DiagramPairing.below_add_left_iff hM w j z).mpr hj

private def joinFormula : OpenFormula sig [N,N,N,N,N] :=
  let i : NT [] [N,N,N,N,N] := fv (.there .here)
  let x : NT [] [N,N,N,N,N] := fv .here
  let f : NT [] [N,N,N,N,N] := fv (.there (.there .here))
  let g : NT [] [N,N,N,N,N] := fv (.there (.there (.there .here)))
  let w : NT [] [N,N,N,N,N] := fv (.there (.there (.there (.there .here))))
  .disj (.conj (DiagramColumns.belowAt i w) (GraphRow.entry f i x)) <|
    .existsE N (.conj (.equal (i.weakenBound N) (sum (w.weakenBound N) (bv .here)))
      (GraphRow.entry (g.weakenBound N) (bv .here) (x.weakenBound N)))

/-- The concatenation, even when either length is nonstandard, preserves
the precise entry relation of each input at its transported indices. -/
theorem join (hM : Theory.Models M Z2) {w z f g : Num M} (wf : Tuple w f) (zg : Tuple z g) :
    ∃ p, Tuple (add w z) p ∧ (∀ i, below i w → ∀ x, EntryValue p i x ↔ EntryValue f i x) ∧
      ∀ j, below j z → ∀ x, EntryValue p (add w j) x ↔ EntryValue g j x := by
  let η := (((Env.empty (M := M)).pushFree (sort := N) w).pushFree (sort := N) g).pushFree (sort := N) f
  obtain ⟨T,t⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) joinFormula η
  have graph i x : column T i x ↔ below i w ∧ EntryValue f i x ∨ ∃ j, i = add w j ∧ EntryValue g j x := by
    apply (t i x).trans
    simp only [joinFormula,Formula.satisfies,GraphRow.entry_read,DiagramColumns.below_read,Term.eval_weakenBound]
    rfl
  have front i (hi : below i w) x : column T i x ↔ EntryValue f i x := by
    rw [graph]
    refine ⟨?_,fun fx => .inl ⟨hi,fx⟩⟩
    rintro (old | ⟨j,rfl,_⟩)
    · exact old.2
    · exact (DiagramPairing.not_add_below hM w j hi).elim
  have back j x : column T (add w j) x ↔ EntryValue g j x := by
    rw [graph]
    refine ⟨?_,fun gx => .inr ⟨j,rfl,gx⟩⟩
    rintro (⟨hi,_⟩ | ⟨k,eq,h⟩)
    · exact (DiagramPairing.not_add_below hM w j hi).elim
    · exact (DiagramPairing.add_left_injective hM eq).symm ▸ h
  have fn : FiniteDiagramCode.Functional T (add w z) := by
    intro i hi
    rcases (DiagramPairing.split_add hM i w z).mp hi with iw | ⟨j,jz,rfl⟩
    · obtain ⟨x,fx,uniq⟩ := wf i iw
      exact ⟨x,(front i iw x).mpr fx,fun y ty => uniq y ((front i iw y).mp ty)⟩
    · obtain ⟨x,gx,uniq⟩ := zg j jz
      exact ⟨x,(back j x).mpr gx,fun y ty => uniq y ((back j y).mp ty)⟩
  obtain ⟨p,code⟩ := GraphRow.code hM T (add w z) fn
  refine ⟨p,?_,fun i hi x => (code i (leftIndex hM z hi) x).trans (front i hi x),
    fun j hj x => (code _ (rightIndex hM w hj) x).trans (back j x)⟩
  intro i hi
  obtain ⟨x,tx,uniq⟩ := fn i hi
  exact ⟨x,(code i hi x).mpr tx,fun y py => uniq y ((code i hi y).mp py)⟩

private def suffixAt : OpenFormula sig [N,N,N,N] :=
  GraphRow.entry (fv (.there (.there .here))) (sum (fv (.there (.there (.there .here)))) (fv (.there .here)))
    (fv .here)

/-- The suffix is again a word that can be used as the next block input. -/
theorem suffix (hM : Theory.Models M Z2) (w z : Num M) {p : Num M} (total : Tuple (add w z) p) :
    ∃ q, Tuple z q ∧ ∀ j, below j z → ∀ x, EntryValue q j x ↔ EntryValue p (add w j) x := by
  let η := ((Env.empty (M := M)).pushFree (sort := N) w).pushFree (sort := N) p
  obtain ⟨T,t⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) suffixAt η
  have graph j x : column T j x ↔ EntryValue p (add w j) x := (t j x).trans (GraphRow.entry_read ..)
  have fn : FiniteDiagramCode.Functional T z := by
    intro j hj
    obtain ⟨x,px,uniq⟩ := total _ (rightIndex hM w hj)
    exact ⟨x,(graph j x).mpr px,fun y hy => uniq y ((graph j y).mp hy)⟩
  obtain ⟨q,code⟩ := GraphRow.code hM T z fn
  refine ⟨q,?_,fun j hj x => (code j hj x).trans (graph j x)⟩
  intro j hj
  obtain ⟨x,px,uniq⟩ := fn j hj
  exact ⟨x,(code j hj x).mpr px,fun y qy => uniq y ((code j hj y).mp qy)⟩

/-- A single numerical replacement for the copied block of a BM4 expansion. -/
structure Witness (W : Code M) (H : Real M) (k a b w z f g image : Num M) : Prop where
  bounded : TupleBelow W.lt z image a
  prefixOrder : ∀ i, below i w → ∀ x, EntryValue f i x →
    ∀ j, below j z → ∀ y, EntryValue image j y → W.lt x y
  prefixRows : ∀ i, below i w → ∀ x, EntryValue f i x →
    ∀ j, below j z → ∀ y, EntryValue g j y → ∀ y', EntryValue image j y' →
      ∀ l, historyEntry H l x y → historyEntry H l x y'
  inside : ∀ j, below j z → ∀ y, EntryValue g j y → ∀ y', EntryValue image j y' →
    ∀ i, below i z → ∀ x, EntryValue g i x → ∀ x', EntryValue image i x' →
      (W.lt y x → W.lt y' x') ∧ ∀ l, historyEntry H l y x → historyEntry H l y' x'
  boundary : ∀ j, below j z → ∀ y, EntryValue g j y → ∀ y', EntryValue image j y' →
    ∀ l, below l k → historyEntry H l y b → historyEntry H l y' a

/-- The retained prefix and copied block may both have nonstandard widths.
One row step supplies all order and row facts for the new block at once. -/
theorem reflect (hM : Theory.Models M Z2) {W : Code M} (wo : IsWellOrder W)
    {h k a b w z f g : Num M} {o H : Real M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (bf : member b W.field) (ab : historyEntry H k a b)
    (low : TupleBelow W.lt w f a) (high : TupleBelow W.lt z g b)
    (starts : ∀ j, below j z → ∀ y, EntryValue g j y → W.lt a y ∨ a = y) :
    ∃ image, Witness W H k a b w z f g image := by
  obtain ⟨lt,_,copy⟩ := (SegmentRows.reflection wo ord rows bf).mp ab
  obtain ⟨p,tp,front,back⟩ := join hM low.1 high.1
  have pb : TupleBelow W.lt (add w z) p b := by
    refine ⟨tp,?_⟩
    intro i hi x px
    rcases (DiagramPairing.split_add hM i w z).mp hi with old | ⟨j,jz,rfl⟩
    · exact wo.trans (low.2 i old x ((front i old x).mp px)) lt
    · exact high.2 j jz x ((back j jz x).mp px)
  obtain ⟨q,c⟩ := copy _ p pb
  obtain ⟨image,total,decoded⟩ := suffix hM w z c.1
  have retained i (hi : below i w) x (fx : EntryValue f i x) : EntryValue q i x := by
    have index := leftIndex hM z hi
    obtain ⟨u,qu,_⟩ := c.1 i index
    have eq := (c.2 i index x ((front i hi x).mpr fx) u qu).2.1 (low.2 i hi x fx)
    exact eq ▸ qu
  have move j (hj : below j z) y (gy : EntryValue g j y) y' (vy : EntryValue image j y') :=
    c.2 _ (rightIndex hM w hj) y ((back j hj y).mpr gy) y' ((decoded j hj y').mp vy)
  refine ⟨image,⟨total,?_⟩,?_,?_,?_,?_⟩
  · intro j hj y' vy
    obtain ⟨y,gy,_⟩ := high.1 j hj
    exact (move j hj y gy y' vy).1
  · intro i hi x fx j hj y' vy
    obtain ⟨y,gy,_⟩ := high.1 j hj
    have xy := (starts j hj y gy).elim (fun ay => wo.trans (low.2 i hi x fx) ay)
      (fun ay => ay ▸ low.2 i hi x fx)
    have prefixCopy := c.2 i (leftIndex hM z hi) x ((front i hi x).mpr fx) x (retained i hi x fx)
    exact (prefixCopy.2.2.2 _ (rightIndex hM w hj) y ((back j hj y).mpr gy) y'
      ((decoded j hj y').mp vy)).1 xy
  · intro i hi x fx j hj y gy y' vy l edge
    have lh := ((SegmentRows.reflection wo ord rows (high.2 j hj y gy).1).mp edge).2.1
    have prefixCopy := c.2 i (leftIndex hM z hi) x ((front i hi x).mpr fx) x (retained i hi x fx)
    exact (prefixCopy.2.2.2 _ (rightIndex hM w hj) y ((back j hj y).mpr gy) y'
      ((decoded j hj y').mp vy)).2 l lh edge
  · intro j hj y gy y' vy i hi x gx x' vx
    have both := (move j hj y gy y' vy).2.2.2 _ (rightIndex hM w hi) x
      ((back i hi x).mpr gx) x' ((decoded i hi x').mp vx)
    exact ⟨both.1,fun l edge => both.2 l
      (((SegmentRows.reflection wo ord rows (high.2 i hi x gx).1).mp edge).2.1) edge⟩
  · intro j hj y gy y' vy l lk edge
    exact (move j hj y gy y' vy).2.2.1 l lk edge

end Z2BM4.ReflectionBlock
