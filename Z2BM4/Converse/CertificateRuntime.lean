import Z2BM4.Converse.CertificateValuation

/-! Opening a prepared request keeps its source and target labels in one
interpretation throughout the certificate. -/
namespace Z2BM4.CertificateRuntime
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real zero succ below pair member column)
open DiagramFormula (historyEntry)
open OrdinalChart (Code IsWellOrder)
open CertificateSyntax (Req Seen fact ready col image Smaller Beta Tuple)
open CertificateInterpretation (V T Test Values)
open CertificateValuation (Raw Lift Candidate Chosen)
universe u
variable {M : Structure.{0,0,0,u} sig}
set_option linter.constructorNameAsVariable false

structure State (M : Structure.{0,0,0,u} sig) where
  W : Code M
  o : Real M
  E : Real M
  D : Real M
  t : Num M
  h : Num M
  w : Num M
  bits : Num M
  f : Num M
  b : Num M
  wo : IsWellOrder W
  ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y
  rows : DiagramRecursion.RowsOn W t o E
  rep : CertificateRank.Rep W E h w bits f b
  fixed : ∀ x y, column D x y ↔ Raw W E w f b x y D

namespace State
variable (st : State M)
def Meaning (s X Y : Num M) := st.W.lt X Y ∧ (s=zero M ∨ ∃ k, s=succ k ∧ historyEntry st.E k X Y)
def GoodFact (s x y : Num M) :=
  ∃ X Y, column st.D x X ∧ column st.D y Y ∧ st.Meaning s X Y
def GoodReady (r : Req (M := M)) := Smaller r ∧ ∃ v, Chosen st.W st.E st.D r v
def TrueItem (item : Num M) :=
  (∃ s x y, item = fact s x y ∧ st.GoodFact s x y) ∨ ∃ r, item=ready r ∧ st.GoodReady r

private theorem different (hM : Theory.Models M Z2) : zero M ≠ succ (zero M) :=
  (show succ (zero M) ≠ zero M from hM _ .nonzero _).symm
private theorem fact_injective (hM : Theory.Models M Z2) {s x y t u v : Num M}
    (eq : fact s x y=fact t u v) : s=t ∧ x=u ∧ y=v := by
  obtain ⟨_,eq⟩ := DiagramPairing.injective hM eq
  obtain ⟨a,eq⟩ := DiagramPairing.injective hM eq
  exact ⟨a,DiagramPairing.injective hM eq⟩

theorem fact_iff (hM : Theory.Models M Z2) (s x y : Num M) : st.TrueItem (fact s x y) ↔ st.GoodFact s x y := by
  refine ⟨?_,fun g => .inl ⟨_,_,_,rfl,g⟩⟩
  rintro (⟨t,u,v,eq,g⟩ | ⟨r,eq,_⟩)
  · obtain ⟨rfl,rfl,rfl⟩ := fact_injective hM eq; exact g
  · exact (different hM (DiagramPairing.injective hM eq).1).elim

theorem ready_iff (hM : Theory.Models M Z2) (r : Req (M := M)) : st.TrueItem (ready r) ↔ st.GoodReady r := by
  refine ⟨?_,fun g => .inr ⟨_,rfl,g⟩⟩
  rintro (⟨_,_,_,eq,_⟩ | ⟨r',eq,g⟩)
  · exact (different hM (DiagramPairing.injective hM eq.symm).1).elim
  · exact (ReflectionChoice.Request.key_injective hM (DiagramPairing.injective hM eq).2) ▸ g

theorem baseVal (_hM : Theory.Models M Z2) : column st.D (zero M) st.b :=
  (st.fixed ..).mpr (.inl ⟨rfl,rfl⟩)
theorem colVal (_hM : Theory.Models M Z2) {i X : Num M} (hi : below i st.w) (fx : GraphRow.EntryValue st.f i X) :
    column st.D (col i) X := (st.fixed ..).mpr (.inr (.inl ⟨i,rfl,hi,fx⟩))
theorem imageVal (_hM : Theory.Models M Z2) {r : Req (M := M)} {j v Y : Num M}
    (sm : Smaller r) (hj : below j r.upperWidth) (ch : Chosen st.W st.E st.D r v)
    (vy : GraphRow.EntryValue v j Y) : column st.D (image r j) Y :=
  (st.fixed ..).mpr (.inr (.inr ⟨r,j,rfl,hj,sm j hj,v,ch,vy⟩))

private theorem distinguish (hM : Theory.Models M Z2) {i j : Num M} {r : Req (M := M)} :
    col i ≠ image r j := by
  intro eq
  exact different hM (DiagramPairing.injective hM (show pair (zero M) i = _ from hM _ .injective _ _ eq)).1

private theorem image_inj (hM : Theory.Models M Z2) {r q : Req (M := M)} {i j : Num M}
    (eq : image r i=image q j) : r=q ∧ i=j := by
  have inner := DiagramPairing.injective hM (show pair (CertificateSyntax.one M) (pair r.key i)=_ from hM _ .injective _ _ eq)
  have keys := DiagramPairing.injective hM inner.2
  exact ⟨ReflectionChoice.Request.key_injective hM keys.1,keys.2⟩

theorem unique (hM : Theory.Models M Z2) {x X Y : Num M} (hx : column st.D x X) (hy : column st.D x Y) : X=Y := by
  have nz (q : Num M) : succ q ≠ zero M := hM _ .nonzero q
  rcases (st.fixed ..).mp hx with ⟨rfl,rfl⟩ | ⟨i,rfl,hi,fx⟩ | ⟨r,j,rfl,hj,_,v,ch,vx⟩
  · rcases (st.fixed ..).mp hy with ⟨_,rfl⟩ | ⟨i,eq,_⟩ | ⟨r,j,eq,_⟩
    · rfl
    · exact (nz _ eq.symm).elim
    · exact (nz _ eq.symm).elim
  · rcases (st.fixed ..).mp hy with ⟨eq,_⟩ | ⟨j,eq,_,fy⟩ | ⟨r,j,eq,_⟩
    · exact (nz _ eq).elim
    · obtain rfl := (DiagramPairing.injective hM (show pair (zero M) i = _ from hM _ .injective _ _ eq)).2
      obtain ⟨v,_,fn⟩ := st.rep.total i hi
      exact (fn _ fx).trans (fn _ fy).symm
    · exact (distinguish hM eq).elim
  · rcases (st.fixed ..).mp hy with ⟨eq,_⟩ | ⟨i,eq,_⟩ | ⟨q,l,eq,_,_,u,ch',uy⟩
    · exact (nz _ eq).elim
    · exact (distinguish hM eq.symm).elim
    · obtain ⟨rfl,rfl⟩ := image_inj hM eq
      obtain rfl := CertificateValuation.choiceUnique hM ch ch'
      obtain ⟨_,_,_,_,_,_,_,_,wit⟩ := ch.1
      obtain ⟨s,_,fn⟩ := wit.bounded.1 j hj
      exact (fn _ vx).trans (fn _ uy).symm

/-- Replace every symbolic entry of a finite input list by its actual chart value. -/
theorem liftWord (hM : Theory.Models M Z2) {w vec : Num M} (tu : Tuple w vec)
    (has : ∀ i x, below i w → Beta vec i x → ∃ y, column st.D x y) : ∃ f, Lift st.D w vec f := by
  let pred : Test := .ex .sym <| .and (.beta V.word V.ix V.sym) (.col .table V.sym V.value)
  let e : Values M := ⟨fun _ => vec,fun _ => st.D⟩
  obtain ⟨G,t⟩ := CertificateInterpretation.graphOf hM pred e .ix .value
  have graph i y : column G i y ↔ ∃ x, Beta vec i x ∧ column st.D x y := t i y
  have fn : FiniteDiagramCode.Functional G w := by
    intro i hi
    obtain ⟨x,vx,xu⟩ := tu i hi
    obtain ⟨y,dy⟩ := has i x hi vx
    refine ⟨y,(graph ..).mpr ⟨x,vx,dy⟩,?_⟩
    intro z gz
    obtain ⟨x',vx',dz⟩ := (graph ..).mp gz
    exact st.unique hM ((xu _ vx') ▸ dz) dy
  obtain ⟨f,fr⟩ := GraphRow.code hM G w fn
  refine ⟨f,fun i hi => ?_,?_⟩
  · obtain ⟨v,gv,uniq⟩ := fn i hi
    exact ⟨v,(fr i hi v).mpr gv,fun y fy => uniq y ((fr i hi y).mp fy)⟩
  · intro i x hi vx y
    obtain ⟨u,_,uniq⟩ := tu i hi
    refine (fr i hi y).trans ((graph ..).trans ⟨?_,fun dy => ⟨x,vx,dy⟩⟩)
    rintro ⟨z,vz,dz⟩
    exact ((uniq z vz).trans (uniq x vx).symm) ▸ dz

theorem prepare (hM : Theory.Models M Z2) {known : Num M → Prop} {r : Req (M := M)}
    (ok : CertificateSyntax.ValidRequest known r) (ih : ∀ s x y, known (fact s x y) → st.GoodFact s x y) :
    st.GoodReady r := by
  obtain ⟨A,B,aA,bB,ab,edge⟩ := ih _ _ _ ok.pivot
  have stable : historyEntry st.E r.row A B := by
    rcases edge with eq | ⟨k,eq,ed⟩
    · exact (hM _ .nonzero _ eq).elim
    · exact (show r.row = k from hM _ .injective _ _ eq) ▸ ed
  obtain ⟨l,lo⟩ := st.liftWord hM ok.lowerTotal (fun i x hi vx => by
    obtain ⟨X,_,dx,_,_⟩ := ih _ _ _ (ok.lower i x ⟨hi,vx⟩)
    exact ⟨X,dx⟩)
  obtain ⟨u,up⟩ := st.liftWord hM ok.upperTotal (fun i x hi vx => by
    obtain ⟨X,_,dx,_,_⟩ := ih _ _ _ (ok.upper i x ⟨hi,vx⟩).2
    exact ⟨X,dx⟩)
  have evalAt {n vec word} (tu : Tuple n vec) (lift : Lift st.D n vec word) i (hi : below i n) X
      (wx : GraphRow.EntryValue word i X) : ∃ x, Beta vec i x ∧ column st.D x X := by
    obtain ⟨x,vx,_⟩ := tu i hi
    exact ⟨x,vx,(lift.2 i x hi vx X).mp wx⟩
  have ord {v x X Y} (dx : column st.D v X) (dy : column st.D x Y) (yes : known (fact (zero M) v x)) : st.W.lt X Y := by
    obtain ⟨a,b,da,db,ed,_⟩ := ih _ _ _ yes
    exact st.unique hM da dx ▸ st.unique hM db dy ▸ ed
  have lb : GraphRow.TupleBelow st.W.lt r.lowerWidth l A := by
    refine ⟨lo.1,?_⟩; intro i hi X wx
    obtain ⟨v,bv,dx⟩ := evalAt ok.lowerTotal lo i hi X wx
    exact ord dx aA (ok.lower i v ⟨hi,bv⟩)
  have ub : GraphRow.TupleBelow st.W.lt r.upperWidth u B := by
    refine ⟨up.1,?_⟩; intro i hi X wx
    obtain ⟨v,bv,dx⟩ := evalAt ok.upperTotal up i hi X wx
    exact ord dx bB (ok.upper i v ⟨hi,bv⟩).2
  obtain ⟨v,wit⟩ := ReflectionBlock.reflect hM st.wo st.ord st.rows ab.2.1 stable lb ub (by
    intro i hi X wx
    obtain ⟨v,bv,dx⟩ := evalAt ok.upperTotal up i hi X wx
    rcases (ok.upper i v ⟨hi,bv⟩).1 with lower | same
    · exact .inl (ord aA dx lower)
    · exact .inr (st.unique hM (same ▸ aA) dx))
  exact ⟨ok.smaller,CertificateValuation.least hM ⟨v,A,B,l,u,aA,bB,lo,up,wit⟩⟩


private def meaningTest : Test :=
  .and (CertificateRank.chartLt V.X V.Y) <|
  .or (.eq V.s .zero) <| .ex .k <| .and (.eq V.s (.succ V.k)) (.col .hist V.k (.pair V.X V.Y))
private def factTest : Test :=
  .ex .X <| .ex .Y <| .and (.col .table V.x V.X) (.and (.col .table V.y V.Y) meaningTest)
private def readyTest : Test :=
  .and (.all .j <| .imp (.small V.j V.m) <| CertificateValuation.safeTest (T.image T.request V.j))
    (.ex .out CertificateValuation.chosenTest)
private def trueTest : Test :=
  .or (.ex .s <| .ex .x <| .ex .y <| .and (.eq V.item (T.fact V.s V.x V.y)) factTest)
    (CertificateValuation.withRequest (.and (.eq V.item (T.ready T.request)) readyTest))

private theorem readyTest_read (e : Values M) : readyTest.holds e ↔
    Smaller (CertificateValuation.reqOf e) ∧ ∃ v,
      Chosen (CertificateValuation.chartOf e) (e.p .hist) (e.p .table) (CertificateValuation.reqOf e) v := by
  simp only [readyTest,Test.holds,CertificateValuation.chosen_read]
  rfl

theorem truthSet (hM : Theory.Models M Z2) : ∃ G : Real M, ∀ i, member i G ↔ st.TrueItem i := by
  let e : Values M := ⟨fun _ => st.b, fun p => match p with | .order => st.W.order | .field => st.W.field | .hist => st.E | _ => st.D⟩
  obtain ⟨G,g⟩ := CertificateInterpretation.realOf hM trueTest e .item
  refine ⟨G,fun i => (g i).trans ?_⟩
  simp only [trueTest,Test.holds,CertificateValuation.bind_read,readyTest_read]
  rfl

end State
end Z2BM4.CertificateRuntime
