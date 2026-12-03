import Z2BM4.Converse.CertificateInterpretation

/-! The public numerical diagrams have an arithmetically readable incidence
table. Their chart labels use the model's numerical finite words. -/
namespace Z2BM4.CertificateRank
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S historyEntry)
open DiagramColumns (Num Real below pair column member)
open CertificateInterpretation (T V P Values Test)
open OrdinalChart (Code IsWellOrder)
open GraphRow (EntryValue)
open CertificateSyntax (Mark)
universe u
variable {M : Structure.{0,0,0,u} sig}
set_option linter.constructorNameAsVariable false

structure Rep (W : Code M) (E : Real M) (h w bits f b : Num M) : Prop where
  inField : member b W.field
  total : GraphRow.Tuple w f
  bounded : ∀ i, below i w → ∀ x, EntryValue f i x → W.lt x b
  pairs : ∀ i, below i w → ∀ x, EntryValue f i x → ∀ j, below j w → ∀ y, EntryValue f j y →
    (below i j → W.lt x y) ∧ ∀ k, below k h → Mark bits k i j → historyEntry E k x y

def Forward (h w bits : Num M) := ∀ k i j, below k h → below i w → below j w → Mark bits k i j → below i j

theorem initial (hM : Theory.Models M Z2) (H : Nat) :
    ∃ (W : Code M) (o E : Real M) (b : Num M), IsWellOrder W ∧
      (∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) ∧
      DiagramRecursion.RowsOn W (FormalEndpoint.number M (H+1)) o E ∧
      ∀ w bits, Forward (FormalEndpoint.number M H) w bits →
        ∃ f, Rep W E (FormalEndpoint.number M H) w bits f b := by
  obtain ⟨W,o,E,b,a,_,wo,ord,rows,ba,_,layers⟩ := DirectSeed.directSeed hM (H+1)
  have hh := (DiagramColumns.below_succ hM (FormalEndpoint.number M H) _).mpr (.inr rfl)
  refine ⟨W,o,E,b,wo,ord,rows,?_⟩
  intro w bits fw
  obtain ⟨f,tot,bd,ps⟩ := DiagramLabels.labels hM W wo ord rows ba.2.1 (layers _ hh) w
  exact ⟨f,ba.1,tot,fun i hi x fx => (bd i hi x fx).1,fun i hi x fx j hj y fy =>
    ⟨fun ij => (ps i j ij hj x y fx fy).1,fun k kh e => (ps i j (fw k i j kh hi hj e) hj x y fx fy).2 k kh⟩⟩

def chartLt (x y : T) : Test := .and (.mem .field x) (.and (.mem .field y) (.col .order x y))
private def binding (i x : V) (body : Test) : Test :=
  .all i <| .imp (.small i V.width) <| .all x <| .imp (.entry V.word i x) body
private def repTest : Test :=
  .and (.mem .field V.base) <| .and (.tuple V.width V.word) <|
  .and (binding .ix .x (chartLt V.x V.base)) <| binding .ix .x <| binding .j .y <|
    .and (.imp (.small V.ix V.j) (chartLt V.x V.y)) <| .all .k <| .imp (.small V.k V.height) <|
      .imp (.beta V.bits (.pair V.k (.pair V.ix V.j)) (.succ .zero)) (.col .hist V.k (.pair V.x V.y))

theorem rankGraph (hM : Theory.Models M Z2) (W : Code M) (E : Real M) (h : Num M) :
    ∃ G : Real M, ∀ x b, column G x b ↔ ∃ w bits f, x = pair w bits ∧ Rep W E h w bits f b := by
  let e : Values M := ⟨fun _ => h,fun p => match p with | .field => W.field | .order => W.order | _ => E⟩
  let test : Test := .ex .width <| .ex .bits <| .ex .word <|
    .and (.eq V.addr (.pair V.width V.bits)) repTest
  obtain ⟨G,g⟩ := CertificateInterpretation.graphOf hM test e .addr .base
  refine ⟨G,fun x b => (g x b).trans ?_⟩
  change (∃ w bits f, x=pair w bits ∧ member b W.field ∧ GraphRow.Tuple w f ∧ _ ∧ _) ↔ _
  exact ⟨fun ⟨w,bits,f,eq,bf,tot,bd,ps⟩ => ⟨w,bits,f,eq,bf,tot,bd,ps⟩,
    fun ⟨w,bits,f,eq,r⟩ => ⟨w,bits,f,eq,r.inField,r.total,r.bounded,r.pairs⟩⟩
end Z2BM4.CertificateRank
