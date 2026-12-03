import Z2BM4.Converse.LeastDiagram

/-! Lexicographic minimization in a Henkin model of Z₂. The induction formula
asks for a whole realizer with a minimal prefix, so every chosen prefix still
extends to a realization. Both the prefix length and the width are internal. -/
namespace Z2BM4.LeastRealization
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below belowAt below_read)

universe u
variable {M : Structure.{0,0,0,u} sig}

structure Tests (F : SortContext sig) where
  valid : Formula sig [S] F
  same : Formula sig [N,S,S] F
  smaller : Formula sig [N,S,S] F

abbrev STerm (B F : SortContext sig) := Term sig B F S

def params (η : Env M B G) (ρ : VariableRenaming F G) : Env M [] F :=
  ⟨Assignment.empty,fun v => η.freeVal (ρ v)⟩

def applySet (φ : Formula sig [S] F) (ρ : VariableRenaming F G) (t : STerm B G) : Formula sig B G :=
  let args : VariableSubstitution sig [S] B G := fun v => match v with | .here => t
  φ.substitute (.map args (fun v => .fvar (ρ v)))

def applyPair (φ : Formula sig [N,S,S] F) (ρ : VariableRenaming F G)
    (t v : STerm B G) (i : NT B G) : Formula sig B G :=
  let args : VariableSubstitution sig [N,S,S] B G := fun p => match p with
    | .here => i | .there .here => v | .there (.there .here) => t
  φ.substitute (.map args (fun p => .fvar (ρ p)))

def At (φ : Formula sig [S] F) (η : Env M [] F) (t : Real M) :=
  φ.satisfies (η.pushBound (sort := S) t)

def AtPair (φ : Formula sig [N,S,S] F) (η : Env M [] F) (t v : Real M) (i : Num M) :=
  φ.satisfies (((η.pushBound (sort := S) t).pushBound (sort := S) v).pushBound (sort := N) i)

theorem applySet_read (φ : Formula sig [S] F) (ρ : VariableRenaming F G) (t : STerm B G)
    (η : Env M B G) : (applySet φ ρ t).satisfies η ↔ At φ (params η ρ) (t.eval η) := by
  rw [applySet, Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg (fun e => φ.satisfies e); apply Env.ext
  · intro _ p; repeat' (first | rfl | cases ‹Variable _ _›)
  · intro _ p; rfl

theorem applyPair_read (φ : Formula sig [N,S,S] F) (ρ : VariableRenaming F G)
    (t v : STerm B G) (i : NT B G) (η : Env M B G) :
    (applyPair φ ρ t v i).satisfies η ↔ AtPair φ (params η ρ) (t.eval η) (v.eval η) (i.eval η) := by
  rw [applyPair, Formula.satisfies_substitute]
  apply Iff.of_eq; apply congrArg (fun e => φ.satisfies e); apply Env.ext
  · intro _ p; repeat' (first | rfl | cases ‹Variable _ _›)
  · intro _ p; rfl

/-- The first i coordinates agree as types. -/
def Match (s : Tests F) (η : Env M [] F) (v t : Real M) (i : Num M) : Prop :=
  ∀ j, below j i → AtPair s.same η v t j

def matchAt (s : Tests F) (ρ : VariableRenaming F G) (v t : STerm B G) (i : NT B G) : Formula sig B G :=
  .forallE N <| .imp (belowAt (.bvar .here) (i.weakenBound N))
    (applyPair s.same ρ (v.weakenBound N) (t.weakenBound N) (.bvar .here))

theorem match_read (s : Tests F) (ρ : VariableRenaming F G) (v t : STerm B G) (i : NT B G)
    (η : Env M B G) :
    (matchAt s ρ v t i).satisfies η ↔ Match s (params η ρ) (v.eval η) (t.eval η) (i.eval η) := by
  simp only [matchAt, Formula.satisfies, below_read, applyPair_read, Term.eval_weakenBound]
  rfl

def Minimal (s : Tests F) (η : Env M [] F) (w k : Num M) (t : Real M) : Prop :=
  At s.valid η t ∧ ∀ v, At s.valid η v → ∀ i, below i k → below i w →
    Match s η v t i → ¬ AtPair s.smaller η v t i

private def skipTwo : VariableRenaming F (N::N::F) := fun x => .there (.there x)

/-- Native predicate of a particular realizer with a minimal prefix. -/
def minimalAt (s : Tests F) : Formula sig [S] (N::N::F) :=
  .conj (applySet s.valid skipTwo (.bvar .here)) <| .forallE S <|
    .imp (applySet s.valid skipTwo (.bvar .here)) <| .forallE N <|
    let i := Term.bvar (σ := sig) (.here : Variable [N,S,S] N)
    let v := Term.bvar (σ := sig) (.there .here : Variable [N,S,S] S)
    let t := Term.bvar (σ := sig) (.there (.there .here) : Variable [N,S,S] S)
    .imp (belowAt i (.fvar .here)) <| .imp (belowAt i (.fvar (.there .here))) <|
    .imp (matchAt s skipTwo v t i) (.neg (applyPair s.smaller skipTwo v t i))

theorem minimalAt_read (s : Tests F) (η : Env M [] F) (w k : Num M) (t : Real M) :
    (minimalAt s).satisfies (((η.pushFree (sort := N) w).pushFree (sort := N) k).pushBound t) ↔
    Minimal s η w k t := by
  simp only [minimalAt,Formula.satisfies,applySet_read,below_read,match_read,applyPair_read]
  have orig : params ((η.pushFree (sort := N) w).pushFree (sort := N) k) skipTwo = η := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; rfl
  change Minimal s (params ((η.pushFree w).pushFree k) skipTwo) w k t ↔ Minimal s η w k t
  rw [orig]

private def stage (s : Tests F) : OpenFormula sig (N::N::F) := .existsE S (minimalAt s)

private theorem stage_read (s : Tests F) (η : Env M [] F) (w k : Num M) :
    (stage s).satisfies ((η.pushFree (sort := N) w).pushFree (sort := N) k) ↔
    ∃ t, Minimal s η w k t := exists_congr (minimalAt_read s η w k)

/-- Coordinate minimization is over complete realizers in the fiber of the
already fixed prefix. Each invocation may use a different containing order. -/
def CoordinateMinima (s : Tests F) (η : Env M [] F) (w : Num M) : Prop :=
  ∀ i, below i w → ∀ old, At s.valid η old →
    ∃ t, At s.valid η t ∧ Match s η t old i ∧
      ∀ v, At s.valid η v → Match s η v old i → ¬ AtPair s.smaller η v t i

theorem leastTuple (hM : Theory.Models M Z2) (s : Tests F) (η : Env M [] F) (w : Num M)
    (nonempty : ∃ t, At s.valid η t)
    (sameTrans : ∀ {j v t old}, AtPair s.same η v t j → AtPair s.same η t old j →
      AtPair s.same η v old j)
    (ltCongr : ∀ {j v t old}, AtPair s.smaller η v t j → AtPair s.same η t old j →
      AtPair s.smaller η v old j)
    (minimum : CoordinateMinima s η w) : ∃ t, Minimal s η w w t := by
  apply DiagramColumns.inductionOnFormula hM (stage s) (η.pushFree (sort := N) w)
    (fun k => ∃ t, Minimal s η w k t) (stage_read s η w) _ _ w
  · obtain ⟨t,ht⟩ := nonempty
    exact ⟨t,ht,fun _ _ i hi => (DiagramColumns.below_zero hM i hi).elim⟩
  · rintro k ⟨old,ok,least⟩
    by_cases kw : below k w
    · obtain ⟨t,ht,saved,best⟩ := minimum k kw old ok
      refine ⟨t,ht,fun v hv i hi iw same less => ?_⟩
      rcases (DiagramColumns.below_succ hM i k).mp hi with ik | rfl
      · apply least v hv i ik iw _ (ltCongr less (saved i ik))
        exact fun j ji => sameTrans (same j ji) (saved j (DiagramPairing.below_trans hM ji ik))
      · apply best v hv _ less
        exact fun j ji => sameTrans (same j ji) (saved j ji)
    · refine ⟨old,ok,fun v hv i hi iw => ?_⟩
      rcases (DiagramColumns.below_succ hM i k).mp hi with ik | rfl
      · exact least v hv i ik iw
      · exact (kw iw).elim

end Z2BM4.LeastRealization
