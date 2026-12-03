import Z2BM4.Converse.DiagramKey
import Z2BM4.Converse.ParameterBlocks
import Z2BM4.Converse.OrdinalNaming

/-! The ordinal types distinguished by least realizations of positive
numerical diagrams, for a fixed finite list of native row predicates. -/
namespace Z2BM4.DiagramHull
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real below)
open OrdinalTypes (OrdType typeOf)
universe u
variable {M : Structure.{0,0,0,u} sig} (hM : Theory.Models M Z2)

/-- The same number denotes a type in every isomorphic pointed presentation. -/
def denotes (P : PositiveDiagram.Predicates h F) (η : Env M [] F)
    (n : Num M) (α : OrdType hM) : Prop :=
  ∃ l : OrdinalTypes.Label M, typeOf hM l = α ∧
    LeastNames.Denotes (DiagramKey.allowed P) η n l.code l.point

theorem onChart (P : PositiveDiagram.Predicates h F) (η : Env M [] F)
    (n : Num M) (l : OrdinalTypes.Label M) :
    denotes hM P η n (typeOf hM l) ↔ LeastNames.Denotes (DiagramKey.allowed P) η n l.code l.point := by
  constructor
  · rintro ⟨s,eq,hn⟩
    exact LeastNames.transport hM hn l.wellOrder l.inField ((OrdinalTypes.type_eq hM).mp eq)
  · intro hn; exact ⟨l,rfl,hn⟩

theorem unique (P : PositiveDiagram.Predicates h F) (η : Env M [] F)
    {n : Num M} {α β : OrdType hM} (ha : denotes hM P η n α) (hb : denotes hM P η n β) : α = β := by
  obtain ⟨s,rfl,hs⟩ := ha
  obtain ⟨t,rfl,ht⟩ := hb
  exact (OrdinalTypes.type_eq hM).mpr (LeastNames.functional hM hs ht)

/-- Every coordinate of a realizable diagram has a name for its least value. -/
theorem namedCoordinate (P : PositiveDiagram.Predicates h F) (η : Env M [] F)
    (w o : Num M) (r t : Fin h → Num M) {i : Num M} (hi : below i w)
    (realizes : ∃ tup, PositiveDiagram.Satisfies (DiagramKey.vocabulary P) (DiagramKey.words h)
      (DiagramKey.assign (DiagramKey.inputs η w (PositiveDiagram.key w o r t)) o h r t) tup) :
    ∃ α, denotes hM P η (DiagramColumns.pair (PositiveDiagram.key w o r t) (DiagramColumns.pair w i)) α := by
  let c := PositiveDiagram.key w o r t
  obtain ⟨tup,valid⟩ := realizes
  have atKey := (DiagramKey.atKey hM P η w o r t tup).mpr valid
  have labels := ((PositiveDiagram.valid_read _ _ _ _).mpr valid)
  have wf := (CodedLeastTuple.valid_read _ _ _ _).mp labels
  rw [DiagramKey.assigned_width] at wf
  have full := (CodedLeastTuple.valid_read .here (DiagramKey.allowed P) (DiagramKey.inputs η w c) tup).mpr
    ⟨atKey,wf.2⟩
  obtain ⟨A,a,den⟩ := LeastNames.existsName hM (DiagramKey.allowed P) η c w i hi ⟨tup,full⟩
  let l : OrdinalTypes.Label M := ⟨A,den.1,a,den.2.1⟩
  exact ⟨typeOf hM l,l,rfl,den⟩

/-- At the first gap, all parameters in a finite tuple below the cut have
defining blocks that can be collected in a single real of the model. -/
theorem parameterBlocksBelow (P : PositiveDiagram.Predicates h F) (η : Env M [] F)
    (a : OrdType hM) (before : ∀ α, OrdinalTypes.lt hM α a → ∃ n, denotes hM P η n α)
    (A : OrdinalChart.Code M) (wo : OrdinalChart.IsWellOrder A) (graph : Real M) (w : Num M)
    (inside : ∀ i, below i w → ∃ p, DiagramColumns.column graph i p ∧
      ∃ hp : DiagramColumns.member p A.field, OrdinalTypes.lt hM (typeOf hM ⟨A,wo,p,hp⟩) a)
    (single : ∀ i, below i w → ∀ {p q}, DiagramColumns.column graph i p → DiagramColumns.column graph i q → p = q) :
    ∃ rows : Real M, ∀ i, below i w → ∃ t c b k, ParameterWitnesses.Row rows i t ∧
      ∀ p, DiagramColumns.column graph i p → LeastNames.Coordinate (DiagramKey.allowed P) η c b k t A p := by
  apply ParameterBlocks.pack hM _ η A graph w _ single
  intro i iw
  obtain ⟨p,pos,hp,pa⟩ := inside i iw
  obtain ⟨n,hn⟩ := before _ pa
  exact ⟨p,pos,n,(onChart hM P η n ⟨A,wo,p,hp⟩).mp hn⟩

/-- For the actual coordinates of least diagram realizations, the gap is
either followed by a least named endpoint or has no named types above it. -/
theorem firstGap (P : PositiveDiagram.Predicates h F) (η : Env M [] F) :
    let named := fun α => ∃ n, denotes hM P η n α
    ∃ a, ¬ named a ∧ (∀ α, OrdinalTypes.lt hM α a → named α) ∧
      ((∀ α, named α ↔ OrdinalTypes.lt hM α a) ∨
        ∃ b, named b ∧ OrdinalTypes.lt hM a b ∧
          ∀ α, OrdinalTypes.lt hM α b → (named α ↔ OrdinalTypes.lt hM α a)) := by
  apply OrdinalNaming.gapFromFormula hM (LeastNames.recognizer (DiagramKey.allowed P)) η
    (denotes hM P η) _ (unique hM P η)
  intro n l
  exact (LeastNames.recognizer_read _ η n l.code l.point).trans (onChart hM P η n l).symm

end Z2BM4.DiagramHull
