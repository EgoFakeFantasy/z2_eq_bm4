import Z2BM4.Converse.CertificateInterpretation

/-! Recursion in the model on the first coordinate of a numerical graph.
All output bits at the same input are determined together. -/
namespace Z2BM4.CertificateInterpretation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S)
open DiagramColumns (Num Real pair below column member)
open OrdinalChart (Code)
universe u
variable {M : Structure.{0,0,0,u} sig}
set_option linter.constructorNameAsVariable false

private def fieldTest : Test := .ex .x <| .ex .y <| .eq V.addr (.pair V.x V.y)
private def orderTest : Test :=
  .ex .x <| .ex .y <| .ex .X <| .ex .Y <| .and (.eq V.addr (.pair V.x V.y))
    (.and (.eq V.value (.pair V.X V.Y)) (.small V.x V.X))

private theorem chart (hM : Theory.Models M Z2) (e : Values M) :
    ∃ C : Code M, (∀ v, member v C.field ↔ ∃ x y, v = pair x y) ∧
    ∀ x y z t, C.lt (pair x y) (pair z t) ↔ below x z := by
  obtain ⟨dom,domSpec⟩ := realOf hM fieldTest e .addr
  have domRead v : member v dom ↔ ∃ x y, v=pair x y := domSpec v
  obtain ⟨ord,ordSpec⟩ := graphOf hM orderTest e .addr .value
  have ordRead i j : column ord i j ↔ ∃ x y z t, i=pair x y ∧ j=pair z t ∧ below x z := ordSpec i j
  refine ⟨⟨dom,ord⟩,domRead,fun x y z t => ?_⟩
  constructor
  · rintro ⟨_,_,ed⟩
    obtain ⟨_,_,_,_,eq,eq',sm⟩ := (ordRead ..).mp ed
    exact (DiagramPairing.injective hM eq).1 ▸ (DiagramPairing.injective hM eq').1 ▸ sm
  · exact fun sm => ⟨(domRead _).mpr ⟨_,_,rfl⟩,(domRead _).mpr ⟨_,_,rfl⟩,(ordRead ..).mpr ⟨_,_,_,_,rfl,rfl,sm⟩⟩

/-- The defining formula uses the numerical pair in addr and the previous graph in table. -/
theorem graphRecursion (hM : Theory.Models M Z2) (e : Values M) (φ : Test)
    (Q : Num M → Num M → Real M → Prop)
    (reading : ∀ x y H, φ.holds ((e.atSet .table H).atVar .addr (pair x y)) ↔ Q x y H)
    (locality : ∀ x y H K, (∀ s, below s x → ∀ v, column H s v ↔ column K s v) → (Q x y H ↔ Q x y K)) :
    ∃ Vals : Real M, ∀ x y, column Vals x y ↔ Q x y Vals := by
  obtain ⟨C,dom,ord⟩ := chart hM e
  have least : OrdinalChart.Minimum C := by
    intro P some
    obtain ⟨v,vf,vp⟩ := some
    obtain ⟨x,y,rfl⟩ := (dom _).mp vf
    let ψ : Test := .ex .y (.mem .extra (.pair V.x V.y))
    obtain ⟨D,d⟩ := realOf hM ψ (e.atSet .extra P) .x
    have projects i : member i D ↔ ∃ j, member (pair i j) P := d i
    obtain ⟨i,id,imin⟩ := FirstGap.leastNumber hM D ⟨_,(projects x).mpr ⟨y,vp⟩⟩
    obtain ⟨j,ij⟩ := (projects i).mp id
    refine ⟨pair i j,(dom _).mpr ⟨_,_,rfl⟩,ij,?_⟩
    intro p pi pp
    obtain ⟨s,t,rfl⟩ := (dom p).mp pi.1
    exact imin _ ((ord ..).mp pi) ((projects s).mpr ⟨t,pp⟩)
  obtain ⟨F,t,η,env⟩ := quote e
  let φ' := φ.form ((t.freeS .table).freeN .addr)
  have model x y H : DiagramRecursion.evalRule φ' η (pair x y) H ↔ Q x y H :=
    (φ.read _ _).trans (by rw [freeN_read,freeS_read,env]; exact reading ..)
  obtain ⟨U,un⟩ := DiagramRecursion.history hM C least (fun {x y z} xy yz => by
    obtain ⟨i,j,rfl⟩ := (dom x).mp xy.1
    obtain ⟨k,l,rfl⟩ := (dom y).mp yz.1
    obtain ⟨m,n,rfl⟩ := (dom z).mp yz.2.1
    exact (ord ..).mpr (DiagramPairing.below_trans hM ((ord ..).mp xy) ((ord ..).mp yz))) (fun x xx => by
      obtain ⟨i,j,rfl⟩ := (dom x).mp xx.1
      exact (DiagramPairing.below_irrefl hM i) ((ord ..).mp xx)) φ' η (by
    intro t tf H K same
    obtain ⟨i,j,rfl⟩ := (dom t).mp tf
    exact (model ..).trans ((locality _ _ _ _ (fun s si v => same (pair s v) ((ord ..).mpr si))).trans (model ..).symm))
  exact ⟨U,fun i j => (un _ ((dom _).mpr ⟨i,j,rfl⟩)).trans (model ..)⟩
end Z2BM4.CertificateInterpretation
