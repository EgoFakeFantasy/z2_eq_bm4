import Z2BM4.Converse.CodedLeastTuple

/-! Numerical names for the coordinates of lexicographically least realizing
 tuples. The tuple code and the chart representing its coordinate may vary.
 The diagram code, width, and coordinate are determined by the name. -/
namespace Z2BM4.LeastNames
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real below pair pairAt member)
open CodedLeastTuple (Label tests leastAt least_read liftLabel pushLabel)
open OrdinalChart (Code InitialIso)
open LeastRealization (At Minimal)

universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev Family (F : SortContext sig) := Formula sig [S] (N::N::F)

/-- Slot zero is the internal width and slot one is the numerical diagram code. -/
def parameters (η : Env M [] F) (c w : Num M) : Env M [] (N::N::F) :=
  (η.pushFree (sort := N) c).pushFree (sort := N) w

/-- A particular least tuple and its distinguished coordinate present (A,a). -/
def Coordinate (allowed : Family F) (η : Env M [] F) (c w i : Num M) (t : Real M)
    (A : Code M) (a : Num M) : Prop :=
  below i w ∧ Minimal (tests .here allowed) (parameters η c w) w w t ∧
    ∃ T u, Label t i T u ∧ InitialIso T u A a

/-- A name designates any well-ordered pointed code of the type of its
coordinate. The existential witnesses all belong to the given model. -/
def Denotes (allowed : Family F) (η : Env M [] F) (n : Num M) (A : Code M) (a : Num M) : Prop :=
  OrdinalChart.IsWellOrder A ∧ member a A.field ∧
  ∃ c w i t, n = pair c (pair w i) ∧ Coordinate allowed η c w i t A a

private abbrev bv {B G : SortContext sig} {s} (j : Variable B s) : Term sig B G s := .bvar j
private abbrev fv {B G : SortContext sig} {s} (j : Variable G s) : Term sig B G s := .fvar j
private abbrev liftFour {B G : SortContext sig} {s} (x : Term sig B G s) :=
  (((x.weakenBound N).weakenBound N).weakenBound N).weakenBound S
private abbrev stack (B : SortContext sig) := S::N::N::N::B
private abbrev tuple {B G} : ST (stack B) G := bv .here
private abbrev idx {B G} : NT (stack B) G := bv (.there .here)
private abbrev width {B G} : NT (stack B) G := bv (.there (.there .here))
private abbrev code {B G} : NT (stack B) G := bv (.there (.there (.there .here)))

private def leastSub (ρ : VariableRenaming F G) (c w : NT B G) (t : ST B G) :
    Substitution sig [S] (N::N::F) B G :=
  .map (fun v => match v with | .here => t) (fun v => match v with
    | .here => w | .there v => match v with | .here => c | .there q => fv (ρ q))

private theorem subst_read (allowed : Family F) (ρ : VariableRenaming F G) (η : Env M B G)
    (c w : NT B G) (t : ST B G) :
    ((leastAt .here allowed).substitute (leastSub ρ c w t)).satisfies η ↔
    Minimal (tests .here allowed) (parameters (LeastRealization.params η ρ) (c.eval η) (w.eval η))
      (w.eval η) (w.eval η) (t.eval η) := by
  rw [Formula.satisfies_substitute]
  apply Iff.trans _ (least_read _ _ _ _)
  unfold At
  apply Iff.of_eq
  apply congrArg (fun e => (leastAt .here allowed).satisfies e)
  apply Env.ext
  · intro _ p; cases p with | here => rfl | there p => cases p
  · intro _ p; cases p with | here => rfl | there p => cases p <;> rfl

/-- The same coordinate relation can be used with an explicitly supplied
witness tuple, or with an existentially chosen one as in `rawAt`. -/
def coordinateAt (allowed : Family F) (ρ : VariableRenaming F G) (c w i : NT B G) (t field order : ST B G)
    (a : NT B G) : Formula sig B G :=
  .conj (DiagramColumns.belowAt i w) <|
  .conj ((leastAt .here allowed).substitute (leastSub ρ c w t)) <|
  CodedLeastTuple.withLabel t i <|
    OrdinalChart.initialIsoAt (bv (.there (.there .here))) (bv (.there .here)) (bv .here)
      (liftLabel field) (liftLabel order) (liftLabel a)

theorem coordinate_read (allowed : Family F) (ρ : VariableRenaming F G) (η : Env M B G)
    (c w i : NT B G) (t field order : ST B G) (a : NT B G) :
    (coordinateAt allowed ρ c w i t field order a).satisfies η ↔
      Coordinate allowed (LeastRealization.params η ρ) (c.eval η) (w.eval η) (i.eval η) (t.eval η)
        ⟨field.eval η,order.eval η⟩ (a.eval η) := by
  simp only [coordinateAt,Formula.satisfies,DiagramColumns.below_read,subst_read,
    CodedLeastTuple.withLabel_read,OrdinalChart.initialIso_read,pushLabel,liftLabel,Term.eval_weakenBound]
  rfl

/-- A formula in arbitrary ambient bound and free slots. The renaming locates
 the fixed global parameters of the diagram family. -/
def rawAt (allowed : Family F) (ρ : VariableRenaming F G) (n : NT B G)
    (field order : ST B G) (a : NT B G) : Formula sig B G :=
  .conj (OrdinalChart.wellOrderAt field order) <|
  .conj (.rel () (.cons a (.cons field .nil))) <|
  .existsE N <| .existsE N <| .existsE N <| .existsE S <|
  .conj (.equal (liftFour n) (pairAt code (pairAt width idx))) <|
  coordinateAt allowed ρ code width idx tuple (liftFour field) (liftFour order) (liftFour a)

theorem raw_read (allowed : Family F) (ρ : VariableRenaming F G) (η : Env M B G)
    (n : NT B G) (field order : ST B G) (a : NT B G) :
    (rawAt allowed ρ n field order a).satisfies η ↔
      Denotes allowed (LeastRealization.params η ρ) (n.eval η) ⟨field.eval η,order.eval η⟩ (a.eval η) := by
  simp only [rawAt,Formula.satisfies,OrdinalChart.wellOrder_read,coordinate_read,liftFour,Term.eval_weakenBound]
  rfl

private def skipFour : VariableRenaming F (N::N::S::S::F) :=
  fun v => .there (.there (.there (.there v)))

/-- Free slots are the name, point, field, order, then the family parameters. -/
def recognizer (allowed : Family F) : OpenFormula sig (N::N::S::S::F) :=
  rawAt allowed skipFour (fv .here) (fv (.there (.there .here)))
    (fv (.there (.there (.there .here)))) (fv (.there .here))

theorem recognizer_read (allowed : Family F) (η : Env M [] F) (n : Num M) (A : Code M) (a : Num M) :
    (recognizer allowed).satisfies ((((η.pushFree (sort := S) A.order).pushFree (sort := S) A.field).pushFree
      (sort := N) a).pushFree (sort := N) n) ↔ Denotes allowed η n A a := by
  apply (raw_read _ _ _ _ _ _ _).trans
  apply Iff.of_eq
  apply congrArg (fun e => Denotes allowed e n A a)
  exact Env.ext (fun v => nomatch v) (fun _ => rfl)

/-- The internal width, coordinate, and diagram code coincide by injectivity
 of numerical pairing. Two least tuples then assign the same ordinal type. -/
theorem functional (hM : Theory.Models M Z2) {allowed : Family F} {η : Env M [] F} {n : Num M}
    {A B : Code M} {a b : Num M} (ha : Denotes allowed η n A a) (hb : Denotes allowed η n B b) :
    InitialIso A a B b := by
  obtain ⟨_,_,c,w,i,t,nt,iw,tm,T,u,tl,ta⟩ := ha
  obtain ⟨_,_,c',w',i',v,nv,_,vm,V,z,vl,vb⟩ := hb
  obtain ⟨rfl,wi⟩ := DiagramPairing.injective hM (nt.symm.trans nv)
  obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM wi
  let e := parameters η c w
  have same := CodedLeastTuple.least_unique hM .here allowed e ((least_read _ _ _ _).mpr tm)
    ((least_read _ _ _ _).mpr vm) i iw
  obtain ⟨T',u',V',z',tl',vl',tv⟩ := (CodedLeastTuple.comparison_read .equal e t v i).mp same
  obtain ⟨rfl,rfl⟩ := tl.determined hM tl'
  obtain ⟨rfl,rfl⟩ := vl.determined hM vl'
  exact ((ta.symm hM).trans hM tv).trans hM vb

/-- Changing the pointed presentation of a type preserves the same raw name. -/
theorem transport (hM : Theory.Models M Z2) {allowed : Family F} {η : Env M [] F} {n : Num M}
    {A B : Code M} {a b : Num M} (ha : Denotes allowed η n A a)
    (wo : OrdinalChart.IsWellOrder B) (hb : member b B.field) (ab : InitialIso A a B b) :
    Denotes allowed η n B b := by
  obtain ⟨_,_,c,w,i,t,nt,iw,hm,T,u,tl,ta⟩ := ha
  exact ⟨wo,hb,c,w,i,t,nt,iw,hm,T,u,tl,ta.trans hM ab⟩

/-- Naming one coordinate of an arbitrary least witness requires no choice
 of a canonical chart representing its type. -/
theorem nameOfLeast (hM : Theory.Models M Z2) (allowed : Family F) (η : Env M [] F)
    {c w i : Num M} {t : Real M} {A : Code M} {a : Num M} (iw : below i w)
    (hm : Minimal (tests .here allowed) (parameters η c w) w w t) (label : Label t i A a) :
    Denotes allowed η (pair c (pair w i)) A a :=
  ⟨label.wellOrder,label.inField,c,w,i,t,rfl,iw,hm,A,a,label,InitialIso.refl hM A a⟩

theorem existsName (hM : Theory.Models M Z2) (allowed : Family F) (η : Env M [] F)
    (c w i : Num M) (iw : below i w)
    (realizable : ∃ t, At (tests .here allowed).valid (parameters η c w) t) :
    ∃ A a, Denotes allowed η (pair c (pair w i)) A a := by
  obtain ⟨t,hm⟩ := CodedLeastTuple.existsLeast hM .here allowed (parameters η c w) realizable
  obtain ⟨A,a,label⟩ := ((CodedLeastTuple.valid_read _ _ _ _).mp hm.1).2 i iw
  exact ⟨A,a,nameOfLeast hM allowed η iw hm label⟩

end Z2BM4.LeastNames
