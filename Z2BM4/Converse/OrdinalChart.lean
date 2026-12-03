import Z2BM4.Converse.DiagramPairing

/-! Initial segments of coded orders in the native language of Z₂.
A label is a numerical point in an order code. Its ordinal type is the
order type of its strict predecessors. Isomorphisms are graphs in the
set domain of the model, including when its numbers are nonstandard. -/
namespace Z2BM4.OrdinalChart

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column columnAt)
universe u
variable {M : Structure.{0,0,0,u} sig}

structure Code (M : Structure.{0,0,0,u} sig) where
  field : Real M
  order : Real M

def Code.lt (A : Code M) (x y : Num M) : Prop :=
  member x A.field ∧ member y A.field ∧ column A.order x y

/-- Only sets present in the model occur in this minimum principle. -/
def Minimum (A : Code M) : Prop :=
  ∀ P : Real M, (∃ x, member x A.field ∧ member x P) →
    ∃ p, member p A.field ∧ member p P ∧ ∀ r, A.lt r p → ¬member r P

/-- A graph gives a bijection of the two segments and preserves and
reflects their strict order. Points outside the segments are excluded. -/
def IsoGraph (A : Code M) (a : Num M) (B : Code M) (b : Num M) (G : Real M) : Prop :=
  (∀ x y, column G x y → A.lt x a ∧ B.lt y b) ∧
  (∀ x, A.lt x a → ∃ y, column G x y) ∧
  (∀ y, B.lt y b → ∃ x, column G x y) ∧
  (∀ x y z w, column G x y → column G z w →
    (x = z ↔ y = w) ∧ (A.lt x z ↔ B.lt y w))

def InitialIso (A : Code M) (a : Num M) (B : Code M) (b : Num M) : Prop :=
  ∃ G, IsoGraph A a B b G

def Below (A : Code M) (a : Num M) (B : Code M) (b : Num M) : Prop :=
  ∃ r, B.lt r b ∧ InitialIso A a B r

private abbrev v0 {B F : SortContext sig} : NT (N::B) F := .bvar .here
private abbrev v1 {B F : SortContext sig} : NT (N::N::B) F := .bvar (.there .here)
private abbrev v2 {B F : SortContext sig} : NT (N::N::N::B) F := .bvar (.there (.there .here))
private abbrev v3 {B F : SortContext sig} : NT (N::N::N::N::B) F := .bvar (.there (.there (.there .here)))
private abbrev wk {B F : SortContext sig} {s} (t : Term sig B F s) := t.weakenBound N
private abbrev memAt (x : NT B F) (P : DiagramFormula.ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))

def ltAt (field order : DiagramFormula.ST B F) (x y : NT B F) : Formula sig B F :=
  .conj (memAt x field) (.conj (memAt y field) (columnAt order x y))

theorem lt_read (η : Env M B F) (field order : DiagramFormula.ST B F) (x y : NT B F) :
    (ltAt field order x y).satisfies η ↔
      (Code.mk (field.eval η) (order.eval η)).lt (x.eval η) (y.eval η) := Iff.rfl

def minimumAt (field order : DiagramFormula.ST B F) : Formula sig B F :=
  let f := field.weakenBound S
  let o := order.weakenBound S
  let P : DiagramFormula.ST (S::B) F := .bvar .here
  .forallE S <| .imp (.existsE N (.conj (memAt v0 (wk f)) (memAt v0 (wk P))))
    (.existsE N (.conj (memAt v0 (wk f)) <| .conj (memAt v0 (wk P))
      (.forallE N (.imp (ltAt (wk (wk f)) (wk (wk o)) v0 v1) (.neg (memAt v0 (wk (wk P))))))))

theorem minimum_read (η : Env M B F) (field order : DiagramFormula.ST B F) :
    (minimumAt field order).satisfies η ↔ Minimum ⟨field.eval η,order.eval η⟩ := by
  simp only [minimumAt, Formula.satisfies, memAt, lt_read, wk, Arguments.eval, Term.eval_weakenBound]
  rfl

private structure IsoTerms (B F : SortContext sig) where
  af : DiagramFormula.ST B F
  ao : DiagramFormula.ST B F
  a : NT B F
  bf : DiagramFormula.ST B F
  bo : DiagramFormula.ST B F
  b : NT B F
  g : DiagramFormula.ST B F

private def IsoTerms.up (p : IsoTerms B F) : IsoTerms (N::B) F :=
  ⟨wk p.af,wk p.ao,wk p.a,wk p.bf,wk p.bo,wk p.b,wk p.g⟩

private def isoGraphAt (c : IsoTerms B F) : Formula sig B F :=
  let p := c.up
  let q := p.up
  let s := q.up.up
  .conj (.forallE N (.forallE N (.imp (columnAt q.g v1 v0)
    (.conj (ltAt q.af q.ao v1 q.a) (ltAt q.bf q.bo v0 q.b))))) <|
  .conj (.forallE N (.imp (ltAt p.af p.ao v0 p.a) (.existsE N (columnAt q.g v1 v0)))) <|
  .conj (.forallE N (.imp (ltAt p.bf p.bo v0 p.b) (.existsE N (columnAt q.g v0 v1)))) <|
  .forallE N <| .forallE N <| .forallE N <| .forallE N <|
    .imp (columnAt s.g v3 v2) <| .imp (columnAt s.g v1 v0) <|
      .conj (.iff (.equal v3 v1) (.equal v2 v0))
        (.iff (ltAt s.af s.ao v3 v1) (ltAt s.bf s.bo v2 v0))

private theorem isoGraph_read (η : Env M B F) (c : IsoTerms B F) :
    (isoGraphAt c).satisfies η ↔ IsoGraph ⟨c.af.eval η,c.ao.eval η⟩ (c.a.eval η)
      ⟨c.bf.eval η,c.bo.eval η⟩ (c.b.eval η) (c.g.eval η) := by
  simp only [isoGraphAt, Formula.satisfies, lt_read, DiagramColumns.column_read,
    IsoTerms.up, wk, Term.eval_weakenBound]
  rfl

/-- The two sets and numerical endpoint of each chart are terms in the
current context. The sole set quantifier selects the isomorphism graph. -/
def initialIsoAt (af ao : DiagramFormula.ST B F) (a : NT B F) (bf bo : DiagramFormula.ST B F) (b : NT B F) :
    Formula sig B F :=
  .existsE S (isoGraphAt ⟨af.weakenBound S,ao.weakenBound S,a.weakenBound S,
    bf.weakenBound S,bo.weakenBound S,b.weakenBound S,.bvar .here⟩)

theorem initialIso_read (η : Env M B F) (af ao : DiagramFormula.ST B F) (a : NT B F)
    (bf bo : DiagramFormula.ST B F) (b : NT B F) :
    (initialIsoAt af ao a bf bo b).satisfies η ↔
      InitialIso ⟨af.eval η,ao.eval η⟩ (a.eval η) ⟨bf.eval η,bo.eval η⟩ (b.eval η) := by
  simp only [initialIsoAt,Formula.satisfies,isoGraph_read,Term.eval_weakenBound]
  rfl

def belowAt (af ao : DiagramFormula.ST B F) (a : NT B F) (bf bo : DiagramFormula.ST B F) (b : NT B F) :
    Formula sig B F :=
  .existsE N (.conj (ltAt (wk bf) (wk bo) v0 (wk b))
    (initialIsoAt (wk af) (wk ao) (wk a) (wk bf) (wk bo) v0))

theorem below_read (η : Env M B F) (af ao : DiagramFormula.ST B F) (a : NT B F) (bf bo : DiagramFormula.ST B F) (b : NT B F) :
    (belowAt af ao a bf bo b).satisfies η ↔
      Below ⟨af.eval η,ao.eval η⟩ (a.eval η) ⟨bf.eval η,bo.eval η⟩ (b.eval η) := by
  simp only [belowAt,Formula.satisfies,lt_read,initialIso_read,wk,Term.eval_weakenBound]
  rfl

private abbrev front {s F} : Term sig B (s::F) s := .fvar .here
private abbrev second {s t F} : Term sig B (s::t::F) t := .fvar (.there .here)
private abbrev leftTerm {F} : NT B (N::N::F) := second
private abbrev rightTerm {F} : NT B (N::N::F) := front

private def composable : OpenFormula sig [N,N,S,S] :=
  let g : DiagramFormula.ST [N] [N,N,S,S] := .fvar (.there (.there .here))
  let k : DiagramFormula.ST [N] [N,N,S,S] := .fvar (.there (.there (.there .here)))
  .existsE N (.conj (columnAt g leftTerm v0) (columnAt k v0 rightTerm))

private theorem composeGraphs (hM : Theory.Models M Z2) (G K : Real M) :
    ∃ L : Real M, ∀ x z, column L x z ↔ ∃ y, column G x y ∧ column K y z := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) K).pushFree (sort := S) G
  obtain ⟨L,hL⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) composable η
  exact ⟨L,fun x z => (hL x z).trans Iff.rfl⟩

theorem InitialIso.trans (hM : Theory.Models M Z2) {A B C : Code M} {a b c : Num M}
    (f : InitialIso A a B b) (g : InitialIso B b C c) : InitialIso A a C c := by
  obtain ⟨G,Gmaps,Gdom,Gonto,Grules⟩ := f
  obtain ⟨K,Kmaps,Kdom,Konto,Krules⟩ := g
  obtain ⟨L,hL⟩ := composeGraphs hM G K
  refine ⟨L,?_,?_,?_,?_⟩
  · intro x z h
    obtain ⟨y,hxy,hyz⟩ := (hL x z).mp h
    exact ⟨(Gmaps _ _ hxy).1,(Kmaps _ _ hyz).2⟩
  · intro x hx
    obtain ⟨y,hxy⟩ := Gdom x hx
    obtain ⟨z,hyz⟩ := Kdom y (Gmaps _ _ hxy).2
    exact ⟨z,(hL _ _).mpr ⟨y,hxy,hyz⟩⟩
  · intro z hz
    obtain ⟨y,hyz⟩ := Konto z hz
    obtain ⟨x,hxy⟩ := Gonto y (Kmaps _ _ hyz).1
    exact ⟨x,(hL _ _).mpr ⟨y,hxy,hyz⟩⟩
  · intro x z u v g1 g2
    obtain ⟨y,xy,yz⟩ := (hL _ _).mp g1
    obtain ⟨w,uw,wv⟩ := (hL _ _).mp g2
    have fore := Grules _ _ _ _ xy uw
    have aft := Krules _ _ _ _ yz wv
    exact ⟨fore.1.trans aft.1,fore.2.trans aft.2⟩

private def restricted : OpenFormula sig [N,N,N,S,S,S] :=
  let r : NT [] [N,N,N,S,S,S] := .fvar (.there (.there .here))
  let f : DiagramFormula.ST [] [N,N,N,S,S,S] := .fvar (.there (.there (.there .here)))
  let o : DiagramFormula.ST [] [N,N,N,S,S,S] := .fvar (.there (.there (.there (.there .here))))
  let G : DiagramFormula.ST [] [N,N,N,S,S,S] := .fvar (.there (.there (.there (.there (.there .here)))))
  .conj (columnAt G leftTerm rightTerm) (ltAt f o leftTerm r)

private theorem restrictGraph (hM : Theory.Models M Z2) (G : Real M) (A : Code M) (r : Num M) :
    ∃ K : Real M, ∀ x y, column K x y ↔ column G x y ∧ A.lt x r := by
  let η := ((((Env.empty (M := M)).pushFree (sort := S) G).pushFree
    (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := N) r
  obtain ⟨K,hK⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) restricted η
  exact ⟨K,fun x y => (hK x y).trans Iff.rfl⟩

/-- Restrict the actual graph at one matched pair. The membership equation
preserves its identity when transporting tuples between initial segments. -/
theorem IsoGraph.restrict (hM : Theory.Models M Z2) {A B : Code M}
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z)
    (transB : ∀ {x y z}, B.lt x y → B.lt y z → B.lt x z)
    {a b r q : Num M} {G : Real M} (g : IsoGraph A a B b G) (Grq : column G r q) :
    ∃ K, IsoGraph A r B q K ∧ ∀ x y, column K x y ↔ column G x y ∧ A.lt x r := by
  obtain ⟨Gmaps,Gdom,Gonto,Grules⟩ := g
  have hr := (Gmaps _ _ Grq).1
  obtain ⟨K,hK⟩ := restrictGraph hM G A r
  refine ⟨K,⟨?_,?_,?_,?_⟩,hK⟩
  · intro x y xy
    obtain ⟨old,xr⟩ := (hK x y).mp xy
    exact ⟨xr,((Grules _ _ _ _ old Grq).2).mp xr⟩
  · intro x xr
    obtain ⟨y,xy⟩ := Gdom x (transA xr hr)
    exact ⟨y,(hK _ _).mpr ⟨xy,xr⟩⟩
  · intro y yq
    obtain ⟨x,xy⟩ := Gonto y (transB yq (Gmaps _ _ Grq).2)
    exact ⟨x,(hK _ _).mpr ⟨xy,((Grules _ _ _ _ xy Grq).2).mpr yq⟩⟩
  · intro x y z w xy zw
    exact Grules _ _ _ _ ((hK _ _).mp xy).1 ((hK _ _).mp zw).1

/-- Restrict the same coded isomorphism at a source point r. Its actual
image q lies below b and the restricted graph is a real of this model. -/
theorem InitialIso.restrict (hM : Theory.Models M Z2) {A B : Code M}
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z)
    (transB : ∀ {x y z}, B.lt x y → B.lt y z → B.lt x z)
    {a b r : Num M} (f : InitialIso A a B b) (hr : A.lt r a) :
    ∃ q, B.lt q b ∧ InitialIso A r B q := by
  obtain ⟨G,g⟩ := f
  obtain ⟨q,rq⟩ := g.2.1 r hr
  obtain ⟨K,hK,_⟩ := g.restrict hM transA transB rq
  exact ⟨q,(g.1 r q rq).2,K,hK⟩

/-- Move a strictly smaller label into a fixed chart across the isomorphism
at its endpoint. The resulting point and graph are actual model objects. -/
theorem pullBelow (hM : Theory.Models M Z2) {A B C : Code M}
    (transB : ∀ {x y z}, B.lt x y → B.lt y z → B.lt x z)
    (transC : ∀ {x y z}, C.lt x y → C.lt y z → C.lt x z)
    {a b c : Num M} (ab : Below A a B b) (bc : InitialIso B b C c) : Below A a C c := by
  obtain ⟨r,rb,ar⟩ := ab
  obtain ⟨q,qc,rq⟩ := bc.restrict hM transB transC rb
  exact ⟨q,qc,ar.trans hM rq⟩

/-- Choose a least feasible coordinate using one current realization as its
chart. A witness is an arbitrary object T with a chart and point. A point
in W is feasible exactly when some candidate realizes its initial segment.
The answer includes a candidate and its actual isomorphism into W. -/
theorem leastCoordinate {T : Type v} (hM : Theory.Models M Z2)
    (chart : T → Code M) (point : T → Num M) (feasible : T → Prop)
    (W : Code M) (minW : Minimum W)
    (transW : ∀ {x y z}, W.lt x y → W.lt y z → W.lt x z)
    (transC : ∀ t, ∀ {x y z}, (chart t).lt x y → (chart t).lt y z → (chart t).lt x z)
    (φ : OpenFormula sig (N::F)) (η : Env M [] F)
    (read : ∀ r, φ.satisfies (η.pushFree r) ↔
      ∃ t, feasible t ∧ InitialIso (chart t) (point t) W r)
    (start : ∃ r, member r W.field ∧ φ.satisfies (η.pushFree r)) :
    ∃ t p, feasible t ∧ member p W.field ∧ InitialIso (chart t) (point t) W p ∧
      ∀ u, feasible u → ¬Below (chart u) (point u) (chart t) (point t) := by
  obtain ⟨P,hP⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension φ)) η
  obtain ⟨r,fieldR,hr⟩ := start
  obtain ⟨p,fieldP,hp,minimum⟩ := minW P ⟨r,fieldR,(hP r).mpr hr⟩
  obtain ⟨t,ht,iso⟩ := (read p).mp ((hP p).mp hp)
  refine ⟨t,p,ht,fieldP,iso,?_⟩
  intro u hu lower
  obtain ⟨q,qp,uq⟩ := pullBelow hM (transC t) transW lower iso
  exact minimum q qp ((hP q).mpr ((read q).mpr ⟨u,hu,uq⟩))

private def transposeTest : OpenFormula sig [N,N,S] :=
  columnAt (.fvar (.there (.there .here))) rightTerm leftTerm

private theorem transposeGraph (hM : Theory.Models M Z2) (G : Real M) :
    ∃ K : Real M, ∀ y x, column K y x ↔ column G x y := by
  exact DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) transposeTest
    ((Env.empty (M := M)).pushFree (sort := S) G)

theorem InitialIso.symm (hM : Theory.Models M Z2) {A B : Code M} {a b : Num M}
    (iso : InitialIso A a B b) : InitialIso B b A a := by
  obtain ⟨G,maps,dom,onto,pres⟩ := iso
  obtain ⟨K,hK⟩ := transposeGraph hM G
  refine ⟨K,(fun y x h => (maps x y ((hK y x).mp h)).symm),?_,?_,?_⟩
  · intro y hy
    obtain ⟨x,xy⟩ := onto y hy
    exact ⟨x,(hK _ _).mpr xy⟩
  · intro x hx
    obtain ⟨y,xy⟩ := dom x hx
    exact ⟨y,(hK _ _).mpr xy⟩
  · intro y x w z xy zw
    obtain ⟨eq,lt⟩ := pres _ _ _ _ ((hK _ _).mp xy) ((hK _ _).mp zw)
    exact ⟨eq.symm,lt.symm⟩

private def identityTest : OpenFormula sig [N,N,N,S,S] :=
  .conj (.equal leftTerm rightTerm) (ltAt (.fvar (.there (.there (.there .here))))
    (.fvar (.there (.there (.there (.there .here))))) leftTerm (.fvar (.there (.there .here))))

theorem InitialIso.refl (hM : Theory.Models M Z2) (A : Code M) (a : Num M) :
    InitialIso A a A a := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := N) a
  obtain ⟨G,hG⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) identityTest η
  change ∀ x y, column G x y ↔ x = y ∧ A.lt x a at hG
  refine ⟨G,?_,fun x hx => ⟨x,(hG x x).mpr ⟨rfl,hx⟩⟩,fun y hy => ⟨y,(hG y y).mpr ⟨rfl,hy⟩⟩,?_⟩
  · intro x y hv
    obtain ⟨rfl,h⟩ := (hG _ _).mp hv
    exact ⟨h,h⟩
  · intro x y z w xy zw
    obtain ⟨rfl,_⟩ := (hG _ _).mp xy
    obtain ⟨rfl,_⟩ := (hG _ _).mp zw
    exact ⟨Iff.rfl,Iff.rfl⟩

private def movedDown : OpenFormula sig [N,S,S,S] :=
  let f : DiagramFormula.ST [N] [N,S,S,S] := .fvar (.there .here)
  let o : DiagramFormula.ST [N] [N,S,S,S] := .fvar (.there (.there .here))
  let G : DiagramFormula.ST [N] [N,S,S,S] := .fvar (.there (.there (.there .here)))
  .existsE N (.conj (columnAt G front v0) (ltAt f o v0 front))

/-- A coded segment cannot be isomorphic to its own proper initial segment.
If p were a least point moved down to q, then q is moved below q. -/
theorem noProperIso (hM : Theory.Models M Z2) {A : Code M} (minA : Minimum A)
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z) {a r : Num M} (ra : A.lt r a) : ¬ InitialIso A a A r := by
  rintro ⟨G,maps,dom,_,pres⟩
  let η := (((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := S) A.order).pushFree (sort := S) A.field
  obtain ⟨P,hP⟩ := DiagramColumns.comprehension_read movedDown (hM _ (.comprehension movedDown)) η
  change ∀ x, member x P ↔ ∃ y, column G x y ∧ A.lt y x at hP
  obtain ⟨s,rs⟩ := dom r ra
  obtain ⟨p,_,hp,least⟩ := minA P ⟨r,ra.1,(hP r).mpr ⟨s,rs,(maps _ _ rs).2⟩⟩
  obtain ⟨q,pq,qp⟩ := (hP p).mp hp
  obtain ⟨q',qq'⟩ := dom q (transA qp (maps _ _ pq).1)
  exact least q qp ((hP q).mpr ⟨q',qq',((pres _ _ _ _ qq' pq).2).mp qp⟩)

structure IsWellOrder (A : Code M) : Prop where
  irrefl : ∀ x, ¬A.lt x x
  trans : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z
  compare : ∀ x y, member x A.field → member y A.field → x = y ∨ A.lt x y ∨ A.lt y x
  minimum : Minimum A

/-- A single formula for exactly the four properties used in comparison. -/
def wellOrderAt (field order : DiagramFormula.ST B F) : Formula sig B F :=
  let f := wk field
  let o := wk order
  let f2 := wk f
  let o2 := wk o
  let f3 := wk f2
  let o3 := wk o2
  .conj (.forallE N (.neg (ltAt f o v0 v0))) <|
  .conj (.forallE N (.forallE N (.forallE N (.imp (ltAt f3 o3 v2 v1)
    (.imp (ltAt f3 o3 v1 v0) (ltAt f3 o3 v2 v0)))))) <|
  .conj (.forallE N (.forallE N (.imp (memAt v1 f2) (.imp (memAt v0 f2)
    (.disj (.equal v1 v0) (.disj (ltAt f2 o2 v1 v0) (ltAt f2 o2 v0 v1))))))) (minimumAt field order)

theorem wellOrder_read (η : Env M B F) (field order : DiagramFormula.ST B F) :
    (wellOrderAt field order).satisfies η ↔ IsWellOrder ⟨field.eval η,order.eval η⟩ := by
  simp only [wellOrderAt, Formula.satisfies, lt_read, minimum_read, memAt,
    Arguments.eval, wk, Term.eval_weakenBound]
  exact ⟨fun ⟨a,b,c,d⟩ => ⟨a,fun {_ _ _} => b _ _ _,c,d⟩,
    fun h => ⟨h.irrefl,fun _ _ _ => h.trans,h.compare,h.minimum⟩⟩

/-- Two initial segments of one well-order with the same type end at the
same numerical point. The two source isomorphisms may be different reals. -/
theorem point_unique (hM : Theory.Models M Z2) {A B : Code M} (wo : IsWellOrder B)
    {x y z : Num M} (hy : member y B.field) (hz : member z B.field)
    (xy : InitialIso A x B y) (xz : InitialIso A x B z) : y = z := by
  rcases wo.compare y z hy hz with eq | lt | gt
  · exact eq
  · exact (noProperIso hM wo.minimum wo.trans lt ((xz.symm hM).trans hM xy)).elim
  · exact (noProperIso hM wo.minimum wo.trans gt ((xy.symm hM).trans hM xz)).elim

private def missing : OpenFormula sig [N,N,S,S,S] :=
  .conj (ltAt (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here)))) front second)
    (.neg (memAt front (.fvar (.there (.there (.there (.there .here)))))))

/-- A coded downward-closed subfield of a segment ends at a single point,
possibly the original endpoint. Take the first omitted point if one exists. -/
private theorem endOfCut (hM : Theory.Models M Z2) {A : Code M} (wo : IsWellOrder A)
    (a : Num M) (P : Real M)
    (inside : ∀ x, member x P → A.lt x a)
    (lower : ∀ {x z}, A.lt x z → member z P → member x P) :
    ∃ p, (p = a ∨ A.lt p a) ∧ ∀ x, A.lt x p ↔ member x P := by
  classical
  by_cases full : ∀ x, A.lt x a → member x P
  · exact ⟨a,.inl rfl,fun x => ⟨full x,inside x⟩⟩
  · have gap : ∃ x, A.lt x a ∧ ¬member x P := Classical.byContradiction fun none =>
      full (fun x hx => Classical.byContradiction (fun no => none ⟨x,hx,no⟩))
    obtain ⟨z,za,hz⟩ := gap
    let η := ((((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := S) A.order).pushFree
      (sort := S) A.field).pushFree (sort := N) a
    obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read missing (hM _ (.comprehension missing)) η
    change ∀ x, member x D ↔ A.lt x a ∧ ¬member x P at hD
    obtain ⟨p,pField,ph,least⟩ := wo.minimum D ⟨z,za.1,(hD z).mpr ⟨za,hz⟩⟩
    obtain ⟨pa,pMissing⟩ := (hD _).mp ph
    refine ⟨p,.inr pa,fun x => ⟨fun xp => ?_,fun h => ?_⟩⟩
    · exact Classical.byContradiction (fun no => least _ xp ((hD x).mpr ⟨wo.trans xp pa,no⟩))
    · rcases wo.compare x p (inside x h).1 pField with rfl | lt | gt
      · exact (pMissing h).elim
      · exact lt
      · exact (pMissing (lower gt h)).elim

private def inDomain : OpenFormula sig [N,S] :=
  .existsE N (columnAt (.fvar (.there .here)) front v0)

private theorem domainSet (hM : Theory.Models M Z2) (G : Real M) :
    ∃ D : Real M, ∀ x, member x D ↔ ∃ y, column G x y := by
  exact DiagramColumns.comprehension_read inDomain (hM _ (.comprehension inDomain))
    ((Env.empty (M := M)).pushFree (sort := S) G)

private def comparedPairs : OpenFormula sig [N,N,N,N,S,S,S,S] :=
  let a : NT [] [N,N,N,N,S,S,S,S] := .fvar (.there (.there .here))
  let b : NT [] [N,N,N,N,S,S,S,S] := .fvar (.there (.there (.there .here)))
  let af : DiagramFormula.ST [] [N,N,N,N,S,S,S,S] := .fvar (.there (.there (.there (.there .here))))
  let ao : DiagramFormula.ST [] [N,N,N,N,S,S,S,S] := .fvar (.there (.there (.there (.there (.there .here)))))
  let bf : DiagramFormula.ST [] [N,N,N,N,S,S,S,S] := .fvar (.there (.there (.there (.there (.there (.there .here))))))
  let bo : DiagramFormula.ST [] [N,N,N,N,S,S,S,S] := .fvar (.there (.there (.there (.there (.there (.there (.there .here)))))))
  .conj (ltAt af ao leftTerm a) (.conj (ltAt bf bo rightTerm b) (initialIsoAt af ao leftTerm bf bo rightTerm))

private theorem comparisonGraph (hM : Theory.Models M Z2) (A B : Code M) (a b : Num M) :
    ∃ G : Real M, ∀ x y, column G x y ↔ A.lt x a ∧ B.lt y b ∧ InitialIso A x B y := by
  let η := ((((((Env.empty (M := M)).pushFree (sort := S) B.order).pushFree (sort := S) B.field).pushFree
    (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := N) b).pushFree (sort := N) a
  obtain ⟨G,hG⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) comparedPairs η
  refine ⟨G,fun x y => (hG x y).trans ?_⟩
  simp only [comparedPairs,Formula.satisfies,lt_read,initialIso_read]
  rfl

/-- Comparison of any two coded ordinal labels of an arbitrary model of
Z₂. The matching graph is the set of pairs whose strict initial segments
are isomorphic. Its domain and range are initial segments of the given
orders. If both ended early, their endpoints would be another matched pair. -/
theorem comparable (hM : Theory.Models M Z2) {A B : Code M} (wa : IsWellOrder A)
    (wb : IsWellOrder B) (a b : Num M) :
    InitialIso A a B b ∨ Below A a B b ∨ Below B b A a := by
  obtain ⟨G,hG⟩ := comparisonGraph hM A B a b
  obtain ⟨D,hD⟩ := domainSet hM G
  obtain ⟨rev,hrev⟩ := transposeGraph hM G
  obtain ⟨R,hR'⟩ := domainSet hM rev
  have hR (y) : member y R ↔ ∃ x, column G x y := (hR' y).trans (exists_congr (hrev y))
  obtain ⟨p,pa,dom⟩ := endOfCut hM wa a D (fun x hx => by
    obtain ⟨y,xy⟩ := (hD x).mp hx
    exact ((hG _ _).mp xy).1) (fun {x z} xz hz => by
      obtain ⟨w,zw⟩ := (hD z).mp hz
      obtain ⟨za,wb',iso⟩ := (hG _ _).mp zw
      obtain ⟨y,yw,small⟩ := iso.restrict hM wa.trans wb.trans xz
      exact (hD x).mpr ⟨y,(hG _ _).mpr ⟨wa.trans xz za,wb.trans yw wb',small⟩⟩)
  obtain ⟨q,qb,range⟩ := endOfCut hM wb b R (fun y hy => by
    obtain ⟨x,xy⟩ := (hR y).mp hy
    exact ((hG _ _).mp xy).2.1) (fun {y w} yw hw => by
      obtain ⟨z,zw⟩ := (hR w).mp hw
      obtain ⟨za,wb',iso⟩ := (hG _ _).mp zw
      obtain ⟨x,xz,small⟩ := (iso.symm hM).restrict hM wb.trans wa.trans yw
      exact (hR y).mpr ⟨x,(hG _ _).mpr ⟨wa.trans xz za,wb.trans yw wb',small.symm hM⟩⟩)
  have iso : InitialIso A p B q := by
    refine ⟨G,fun x y xy => ⟨(dom x).mpr ((hD x).mpr ⟨y,xy⟩),(range y).mpr ((hR y).mpr ⟨x,xy⟩)⟩,
      fun x xp => (hD x).mp ((dom x).mp xp),fun y yq => (hR y).mp ((range y).mp yq),?_⟩
    intro x y z w xy zw
    obtain ⟨xa,yb,firstIso⟩ := (hG _ _).mp xy
    obtain ⟨za,wb',secondIso⟩ := (hG _ _).mp zw
    refine ⟨⟨fun xz => ?_,fun yw => ?_⟩,⟨fun xz => ?_,fun yw => ?_⟩⟩
    · subst z
      exact point_unique hM wb yb.1 wb'.1 firstIso secondIso
    · subst w
      exact point_unique hM wa xa.1 za.1 (firstIso.symm hM) (secondIso.symm hM)
    · obtain ⟨v,vw,xv⟩ := secondIso.restrict hM wa.trans wb.trans xz
      exact (point_unique hM wb yb.1 vw.1 firstIso xv).symm ▸ vw
    · obtain ⟨u,uz,yu⟩ := (secondIso.symm hM).restrict hM wb.trans wa.trans yw
      exact (point_unique hM wa xa.1 uz.1 (firstIso.symm hM) yu).symm ▸ uz
  rcases pa with rfl | pa <;> rcases qb with rfl | qb
  · exact .inl iso
  · exact .inr (.inl ⟨q,qb,iso⟩)
  · exact .inr (.inr ⟨p,pa,iso.symm hM⟩)
  · exact (wa.irrefl p ((dom p).mpr ((hD p).mpr ⟨q,(hG p q).mpr ⟨pa,qb,iso⟩⟩))).elim

end Z2BM4.OrdinalChart
