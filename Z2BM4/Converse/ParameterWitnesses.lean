import Z2BM4.Converse.LeastRealization

/-! Finite choice for a definable relation between numbers and sets in any
Henkin model of Z₂. The length belongs to the number sort of that model. -/
namespace Z2BM4.ParameterWitnesses
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member below column belowAt columnAt pair pairAt)
open LeastRealization (At STerm)
universe u
variable {M : Structure.{0,0,0,u} sig}

private abbrev fv {B F : SortContext sig} {s} (p : Variable F s) : Term sig B F s := .fvar p
private abbrev bv {B F : SortContext sig} {s} (p : Variable B s) : Term sig B F s := .bvar p
private abbrev memAt (x : NT B F) (t : STerm B F) : Formula sig B F := .rel () (.cons x (.cons t .nil))
private abbrev wk {B F : SortContext sig} {s} (x : Term sig B F s) := x.weakenBound N

/-- The actual set T agrees with column i of the packing W. -/
def Row (W : Real M) (i : Num M) (T : Real M) : Prop := ∀ x, member x T ↔ column W i x

def rowAt (W : STerm B F) (i : NT B F) (T : STerm B F) : Formula sig B F :=
  .forallE N (.iff (memAt (bv .here) (wk T)) (columnAt (wk W) (wk i) (bv .here)))

theorem row_read (η : Env M B F) (W : STerm B F) (i : NT B F) (T : STerm B F) :
    (rowAt W i T).satisfies η ↔ Row (W.eval η) (i.eval η) (T.eval η) := by
  simp only [rowAt,Formula.satisfies,memAt,Arguments.eval,wk,Term.eval_weakenBound,DiagramColumns.column_read]
  rfl

abbrev Test (F : SortContext sig) := Formula sig [S] (N::F)

def holdsAt (φ : Test F) (ρ : VariableRenaming F G) (i : NT B G) (T : STerm B G) : Formula sig B G :=
  let args : VariableSubstitution sig [S] B G := fun p => match p with | .here => T
  let slots : VariableSubstitution sig (N::F) B G := fun p => match p with
    | .here => i | .there q => fv (ρ q)
  φ.substitute (.map args slots)

theorem holds_read (φ : Test F) (ρ : VariableRenaming F G) (η : Env M B G) (i : NT B G) (T : STerm B G) :
    (holdsAt φ ρ i T).satisfies η ↔ At φ ((LeastRealization.params η ρ).pushFree (i.eval η)) (T.eval η) := by
  rw [holdsAt, Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg (fun e => φ.satisfies e); apply Env.ext
  · intro _ p; cases p with | here => rfl | there p => cases p
  · intro _ p; cases p <;> rfl

def Packed (φ : Test F) (η : Env M [] F) (w : Num M) (W : Real M) : Prop :=
  ∀ i, below i w → ∃ T, Row W i T ∧ At φ (η.pushFree i) T

/-- Each requested column contains a full witness for the same formula. -/
def packAt (φ : Test F) (ρ : VariableRenaming F G) (w : NT B G) (W : STerm B G) : Formula sig B G :=
  .forallE N <| .imp (belowAt (bv .here) (wk w)) <| .existsE S <|
  .conj (rowAt ((wk W).weakenBound S) (bv (.there .here)) (bv .here))
    (holdsAt φ ρ (bv (.there .here)) (bv .here))

theorem pack_read (φ : Test F) (ρ : VariableRenaming F G) (η : Env M B G) (w : NT B G) (W : STerm B G) :
    (packAt φ ρ w W).satisfies η ↔ Packed φ (LeastRealization.params η ρ) (w.eval η) (W.eval η) := by
  simp only [packAt,Formula.satisfies,DiagramColumns.below_read,row_read,holds_read,wk,Term.eval_weakenBound]
  rfl

private def overwriteBody : OpenFormula sig [N,N,S,S] :=
  let z : NT [N,N] [N,N,S,S] := fv .here
  let i : NT [N,N] [N,N,S,S] := fv (.there .here)
  let old : STerm [N,N] [N,N,S,S] := fv (.there (.there .here))
  let T : STerm [N,N] [N,N,S,S] := fv (.there (.there (.there .here)))
  let j : NT [N,N] [N,N,S,S] := bv (.there .here)
  let x : NT [N,N] [N,N,S,S] := bv .here
  .existsE N (.existsE N (.conj (.equal z (pairAt j x)) <| .disj (.conj (.equal j i) (memAt x T))
    (.conj (.neg (.equal j i)) (columnAt old j x))))

/-- Replacing a column leaves every other column pointwise unchanged, even
if the old packing already used the column being replaced. -/
theorem overwrite (hM : Theory.Models M Z2) (W T : Real M) (i : Num M) :
    ∃ V, Row V i T ∧ ∀ j, j ≠ i → ∀ x, column W j x ↔ column V j x := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) T).pushFree (sort := S) W).pushFree (sort := N) i
  obtain ⟨V,h⟩ := DiagramColumns.comprehension_read overwriteBody (hM _ (.comprehension _)) η
  have val (j x : Num M) : column V j x ↔ (j = i ∧ member x T) ∨ (j ≠ i ∧ column W j x) := by
    apply (h (pair j x)).trans
    change (∃ k y, pair j x = pair k y ∧ ((k = i ∧ member y T) ∨ (k ≠ i ∧ column W k y))) ↔ _
    refine ⟨?_,fun hx => ⟨j,x,rfl,hx⟩⟩
    rintro ⟨k,y,eq,hx⟩
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
    exact hx
  refine ⟨V,fun x => ?_,fun j ne x => ?_⟩
  · simp [val]
  · simp [val, ne]

private def stage (φ : Test F) : OpenFormula sig (N::F) :=
  let ρ : VariableRenaming F (N::F) := fun p => .there p
  .imp (.forallE N (.imp (belowAt (bv .here) (fv .here))
    (.existsE S (holdsAt φ ρ (bv (.there .here)) (bv .here)))))
    (.existsE S (packAt φ ρ (fv .here) (bv .here)))

private theorem stage_read (φ : Test F) (η : Env M [] F) (w : Num M) :
    (stage φ).satisfies (η.pushFree w) ↔
    ((∀ i, below i w → ∃ T, At φ (η.pushFree i) T) → ∃ W, Packed φ η w W) := by
  let θ : Env M [] F := ⟨Assignment.empty,η.freeVal⟩
  have eq : θ = η := Env.ext (fun v => nomatch v) (fun _ => rfl)
  simp only [stage,Formula.satisfies,DiagramColumns.below_read,holds_read,pack_read]
  change ((∀ i, below i w → ∃ T, At φ (θ.pushFree i) T) → ∃ W, Packed φ θ w W) ↔ _
  rw [eq]

/-- Finite choice for any formula of Z₂, with arbitrary numerical and set
parameters. The packed real belongs to M even for nonstandard widths. -/
theorem pack (hM : Theory.Models M Z2) (φ : Test F) (η : Env M [] F) (w : Num M)
    (given : ∀ i, below i w → ∃ T, At φ (η.pushFree i) T) : ∃ W, Packed φ η w W := by
  apply DiagramColumns.inductionOnFormula hM (stage φ) η _ (stage_read φ η) _ _ w given
  · intro _
    obtain ⟨W,_⟩ := DiagramColumns.emptySet (hM _ (.comprehension _))
    exact ⟨W,fun i hi => (DiagramColumns.below_zero hM i hi).elim⟩
  · intro j ih hs
    obtain ⟨W,hW⟩ := ih (fun i hi => hs i ((DiagramColumns.below_succ hM i j).mpr (.inl hi)))
    obtain ⟨T,hT⟩ := hs j ((DiagramColumns.below_succ hM j j).mpr (.inr rfl))
    obtain ⟨V,row,other⟩ := overwrite hM W T j
    refine ⟨V,fun i hi => ?_⟩
    by_cases e : i = j
    · exact e ▸ ⟨T,row,hT⟩
    · obtain ⟨U,old,hu⟩ := hW i (((DiagramColumns.below_succ hM i j).mp hi).resolve_right e)
      exact ⟨U,fun x => (old x).trans (other i e x),hu⟩

end Z2BM4.ParameterWitnesses
