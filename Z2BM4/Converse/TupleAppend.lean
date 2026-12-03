import Z2BM4.Converse.CommonChart

/-! Concatenation and restriction of tuples with internal numerical widths.
All address graphs are constructed by comprehension in the given model. -/
namespace Z2BM4.TupleAppend
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below member column pair)
open OrdinalChart (Code IsWellOrder)
open CodedLeastTuple (Label)
universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev add := @DiagramPairing.add M
abbrev address (t : Real M) (i a : Num M) : Prop :=
  column t (DiagramColumns.succ (DiagramColumns.succ (DiagramColumns.zero M))) (pair i a)

theorem split (hM : Theory.Models M Z2) (i w z : Num M) :
    below i (add w z) ↔ below i w ∨ ∃ j, below j z ∧ i = add w j := DiagramPairing.split_add hM i w z

structure AtChart (A : Code M) (t : Real M) : Prop where
  fieldBits : ∀ x, member x A.field ↔ column t (DiagramColumns.zero M) x
  orderBits : ∀ x, member x A.order ↔ column t (DiagramColumns.succ (DiagramColumns.zero M)) x

theorem atChartOfLabel {A : Code M} {t : Real M} {i a : Num M} (l : Label t i A a) : AtChart A t :=
  ⟨l.fieldBits,l.orderBits⟩

theorem atChartOfRechart {A : Code M} {old t : Real M} (r : CommonChart.Recharted old A t) : AtChart A t :=
  ⟨r.fieldBits,r.orderBits⟩

theorem atChartOfPacking {A : Code M} {g t : Real M} (r : CommonChart.PackedTuple A g t) : AtChart A t :=
  ⟨r.fieldBits,r.orderBits⟩

theorem AtChart.label {A : Code M} {t : Real M} (h : AtChart A t) {i a : Num M} (wA : IsWellOrder A)
    (atA : member a A.field) (addr : address t i a) (unique : ∀ x, address t i x → x = a) :
    Label t i A a := ⟨h.fieldBits,h.orderBits,addr,unique,atA,wA⟩

theorem AtChart.label_iff {A : Code M} {u v : Real M} (cu : AtChart A u) (cv : AtChart A v)
    {i j : Num M} (same : ∀ a, address u i a ↔ address v j a) (a : Num M) :
    Label u i A a ↔ Label v j A a :=
  ⟨fun l => cv.label l.wellOrder l.inField ((same _).mp l.addressBits) (fun x h => l.unique x ((same _).mpr h)),
   fun l => cu.label l.wellOrder l.inField ((same _).mpr l.addressBits) (fun x h => l.unique x ((same _).mp h))⟩

private abbrev bv {B F : SortContext sig} {k} (v : Variable B k) : Term sig B F k := .bvar v
private abbrev fv {B F : SortContext sig} {k} (v : Variable F k) : Term sig B F k := .fvar v
private abbrev sumAt (a b : NT B F) : NT B F := Term.app (σ := sig) Func.add (.cons a (.cons b .nil))

private def appended : OpenFormula sig [N,N,N,S,S] :=
  let i := fv .here
  let a := fv (.there .here)
  let w := fv (.there (.there .here))
  let u := fv (.there (.there (.there .here)))
  .disj (.conj (DiagramColumns.belowAt i w) (CodedLeastTuple.address u i a)) <|
    .existsE N <| .conj (.equal (fv .here) (sumAt (fv (.there (.there .here))) (bv .here)))
      (CodedLeastTuple.address (fv (.there (.there (.there (.there .here))))) (bv .here) (fv (.there .here)))

/-- Only the width of the first tuple is needed to construct the concatenation.
Every address of the second tuple is transported, even at indices beyond z. -/
theorem append (hM : Theory.Models M Z2) (A : Code M) (u v : Real M) (w z : Num M) :
    ∃ t, AtChart A t ∧ (∀ i, below i w → ∀ a, address t i a ↔ address u i a) ∧
      ∀ j, below j z → ∀ a, address t (add w j) a ↔ address v j a := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) v).pushFree (sort := S) u).pushFree (sort := N) w
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM appended η
  have spec i a : column G i a ↔ (below i w ∧ address u i a) ∨ ∃ j, i = add w j ∧ address v j a := by
    apply (g i a).trans
    simp only [appended, Formula.satisfies,DiagramColumns.below_read,CodedLeastTuple.address_read]
    rfl
  obtain ⟨t,p⟩ := CommonChart.packTuple hM A G
  refine ⟨t,atChartOfPacking p,fun i hi a => (p.addressBits i a).trans ((spec i a).trans ?_),
    fun j _ a => (p.addressBits _ a).trans ((spec _ a).trans ?_)⟩
  · refine ⟨?_,fun got => .inl ⟨hi,got⟩⟩
    rintro (⟨_,yes⟩ | ⟨j,rfl,_⟩)
    · exact yes
    · exact (DiagramPairing.not_add_below hM w j hi).elim
  · refine ⟨?_,fun got => .inr ⟨j,rfl,got⟩⟩
    rintro (⟨hi,_⟩ | ⟨k,eq,yes⟩)
    · exact (DiagramPairing.not_add_below hM w j hi).elim
    · exact (DiagramPairing.add_left_injective hM eq).symm ▸ yes

/-- The projection keeps the two chart columns of the source literally
unchanged and reads each address at its shifted index. -/
structure RightPart (t v : Real M) (w : Num M) : Prop where
  field : ∀ x, column v (DiagramColumns.zero M) x ↔ column t (DiagramColumns.zero M) x
  order : ∀ x, column v (DiagramColumns.succ (DiagramColumns.zero M)) x ↔
    column t (DiagramColumns.succ (DiagramColumns.zero M)) x
  addressBits : ∀ j a, address v j a ↔ address t (add w j) a

theorem RightPart.label_iff {t v : Real M} {w : Num M} (p : RightPart t v w)
    (j : Num M) (A : Code M) (a : Num M) : Label v j A a ↔ Label t (add w j) A a := by
  constructor
  · intro l
    exact ⟨fun x => (l.fieldBits x).trans (p.field x),fun x => (l.orderBits x).trans (p.order x),
      (p.addressBits _ _).mp l.addressBits,fun x h => l.unique _ ((p.addressBits _ _).mpr h),l.inField,l.wellOrder⟩
  · intro l
    exact ⟨fun x => (l.fieldBits x).trans (p.field x).symm,fun x => (l.orderBits x).trans (p.order x).symm,
      (p.addressBits _ _).mpr l.addressBits,fun x h => l.unique _ ((p.addressBits _ _).mp h),l.inField,l.wellOrder⟩

private def shifted : OpenFormula sig [N,N,N,S] :=
  CodedLeastTuple.address (fv (.there (.there (.there .here))))
    (sumAt (fv (.there (.there .here))) (fv .here)) (fv (.there .here))

/-- The left projection is the original real at the restricted width.
The right projection is a real in M even when w is nonstandard. -/
theorem project (hM : Theory.Models M Z2) (t : Real M) (w : Num M) : ∃ v, RightPart t v w := by
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM shifted
    (((Env.empty (M := M)).pushFree (sort := S) t).pushFree (sort := N) w)
  have shift j a : column G j a ↔ address t (add w j) a := g j a
  let z := DiagramColumns.zero M
  let s := @DiagramColumns.succ M
  have nz : ∀ x, s x ≠ z := hM _ .nonzero
  have inj : ∀ x y, s x = s y → x = y := hM _ .injective
  obtain ⟨v,row,keep⟩ := ParameterWitnesses.overwrite hM t G (s (s z))
  exact ⟨v,fun x => (keep z (Ne.symm (nz _)) x).symm,
    fun x => (keep (s z) (fun eq => nz _ (inj _ _ eq).symm) x).symm,
    fun j a => (row (pair j a)).symm.trans (shift j a)⟩

end Z2BM4.TupleAppend
