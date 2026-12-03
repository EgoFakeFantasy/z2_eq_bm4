import Z2BM4.Converse.LeastNames
import Z2BM4.Converse.ParameterWitnesses

/-! Packing the actual least tuples that define an internally finite list of
named parameters. The position of each parameter in the supplied chart is
preserved when its row is reopened. -/
namespace Z2BM4.ParameterBlocks
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below column columnAt)
open OrdinalChart (Code)
open LeastNames (Family Coordinate Denotes)
open LeastRealization (At STerm)
open ParameterWitnesses (Row)
universe u
variable {M : Structure.{0,0,0,u} sig}

private abbrev bv {B F : SortContext sig} {s} (v : Variable B s) : Term sig B F s := .bvar v
private abbrev fv {B F : SortContext sig} {s} (v : Variable F s) : Term sig B F s := .fvar v
private def globals : VariableRenaming F (N::S::S::S::F) := fun p => .there (.there (.there (.there p)))

/-- A supplied tuple realizes a defining block for the parameter at position i.
The first four free slots are i, the position graph, the field, and the order. -/
def definesAt (allowed : Family F) : ParameterWitnesses.Test (S::S::S::F) :=
  .existsE N <| .conj (columnAt (fv (.there .here)) (fv .here) (bv .here)) <|
  .existsE N <| .existsE N <| .existsE N <|
    LeastNames.coordinateAt allowed globals (bv (.there (.there .here))) (bv (.there .here)) (bv .here)
      (bv (.there (.there (.there (.there .here))))) (fv (.there (.there .here)))
      (fv (.there (.there (.there .here)))) (bv (.there (.there (.there .here))))

def environment (η : Env M [] F) (A : Code M) (graph : Real M) : Env M [] (S::S::S::F) :=
  ((η.pushFree (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := S) graph

theorem defines_read (allowed : Family F) (η : Env M [] F) (A : Code M) (graph t : Real M) (i : Num M) :
    At (definesAt allowed) ((environment η A graph).pushFree i) t ↔
    ∃ a, column graph i a ∧ ∃ c b k, Coordinate allowed η c b k t A a := by
  let θ : Env M [] F := ⟨Assignment.empty,η.freeVal⟩
  have env : θ = η := Env.ext (fun v => nomatch v) (fun _ => rfl)
  simp only [At,definesAt,Formula.satisfies,DiagramColumns.column_read,LeastNames.coordinate_read]
  change (∃ a, column graph i a ∧ ∃ c b k, Coordinate allowed θ c b k t A a) ↔ _
  rw [env]

/-- For every parameter position there is one row which is an actual least
diagram realization. Its distinguished coordinate presents exactly that
position in A. No names or witnesses need to be chosen as an external list. -/
theorem pack (hM : Theory.Models M Z2) (allowed : Family F) (η : Env M [] F)
    (A : Code M) (graph : Real M) (w : Num M)
    (named : ∀ i, below i w → ∃ a, column graph i a ∧ ∃ n, Denotes allowed η n A a)
    (single : ∀ i, below i w → ∀ {a a'}, column graph i a → column graph i a' → a = a') :
    ∃ rows : Real M, ∀ i, below i w → ∃ t c b k, Row rows i t ∧
      ∀ a, column graph i a → Coordinate allowed η c b k t A a := by
  have wit i (iw : below i w) : ∃ t, At (definesAt allowed) ((environment η A graph).pushFree i) t := by
    obtain ⟨a,pos,_,_,_,c,b,k,t,_,coord⟩ := named i iw
    exact ⟨t,(defines_read _ _ _ _ _ _).mpr ⟨a,pos,c,b,k,coord⟩⟩
  obtain ⟨rows,packed⟩ := ParameterWitnesses.pack hM (definesAt allowed) (environment η A graph) w wit
  refine ⟨rows,fun i iw => ?_⟩
  obtain ⟨t,row,holds⟩ := packed i iw
  obtain ⟨a,pos,c,b,k,coord⟩ := (defines_read _ _ _ _ _ _).mp holds
  exact ⟨t,c,b,k,row,fun a' pos' => single i iw pos pos' ▸ coord⟩

end Z2BM4.ParameterBlocks
