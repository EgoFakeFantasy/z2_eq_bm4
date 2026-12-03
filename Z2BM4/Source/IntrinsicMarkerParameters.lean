import Z2BM4.Source.IntrinsicCopyNames

namespace Item1IntrinsicMarkerParameters

open YesMetaZFC.BMS

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicQuantified (N S readTy)

open Item1IntrinsicCopyNames (copyNames)

variable {I : Structure sig} {F : SortContext sig}

/-- Extract the actual set parameters, irrespective of the positions of
numerical variables in the Hilbert context. -/
def parameterNames : (G : SortContext sig) → (Variable G S → I.Carrier S) → List (I.Carrier S)
  | List.nil, _ => []
  | .num :: tail, env => parameterNames tail (fun v => env (.there v))
  | .set :: tail, env => env .here :: parameterNames tail (fun v => env (.there v))

theorem parameter_mem (G : SortContext sig) (env : Variable G S → I.Carrier S) (v : Variable G S) :
    env v ∈ parameterNames G env := by
  induction G with
  | nil => cases v
  | cons s G ih =>
    cases s with
    | num => cases v with | there v => exact ih _ v
    | set =>
      cases v with
      | here => exact List.mem_cons_self
      | there v => exact List.mem_cons_of_mem _ (ih _ v)

def parameters (η : Env I [] F) := parameterNames F η.freeVal

/-- The physical owners of the assignment's set parameters precede the
current marker. A name supplied outside the column namespace has no owner. -/
def Earlier (source : NameSource I) (η : Env I [] F) (marker : Nat) : Prop :=
  ∀ (v : Variable F S) i, η.freeVal v = source.name (i+1) → i < marker

private theorem fixedName {a : ValidArray} (source : NameSource I) (copy : ExpansionContext a)
    {X : I.Carrier S} (earlier : ∀ i, X = source.name (i+1) → i < copy.parentColumn) :
    (copyNames source copy).setName X = X := by
  by_cases found : ∃ i, X = source.name (i+1)
  · obtain ⟨i,rfl⟩ := found
    have old := earlier i rfl
    have last := copy.blockLength_pos
    unfold ExpansionContext.blockLength at last
    rw [Item1IntrinsicCopyNames.copyNames_column source copy (show i < copy.lastIndex by omega)]
    simp [Item1RankedReference.copyColumn,old]
  · exact Item1IntrinsicCopyNames.copyNames_outside source copy X (fun i eq => found ⟨i,eq⟩)

private theorem copyColumn_lt {a : ValidArray} (c : ExpansionContext a) {i j} (prior : i < j) :
    Item1RankedReference.copyColumn c 1 i < Item1RankedReference.copyColumn c 1 j := by
  unfold Item1RankedReference.copyColumn
  split <;> split <;> (try simp only [ExpansionContext.copyPosition,ExpansionContext.copyStart,Nat.one_mul]) <;> omega

/-- Move the owner columns, marker and saved assignment together in an outer
BM4 copy. The result is the same invariant as at declaration and therefore
applies again through any finite number of such moves. -/
theorem Earlier.copy {source : NameSource I} {η : Env I [] F} {marker}
    (old : Earlier source η marker) {a : ValidArray} (c : ExpansionContext a) (live : marker < c.lastIndex) :
    Earlier source ((copyNames source c).env η) (Item1RankedReference.copyColumn c 1 marker) := by
  intro v j found
  change (copyNames source c).setName (η.freeVal v) = source.name (j+1) at found
  by_cases h : ∃ i, η.freeVal v = source.name (i+1)
  · obtain ⟨i,eq⟩ := h
    have earlier := old v i eq
    rw [eq,Item1IntrinsicCopyNames.copyNames_column source c (Nat.lt_trans earlier live)] at found
    have addr := Nat.succ.inj (source.injective found)
    exact addr ▸ copyColumn_lt c earlier
  · have fixed := Item1IntrinsicCopyNames.copyNames_outside source c (η.freeVal v) (fun i eq => h ⟨i,eq⟩)
    exact False.elim (h ⟨j,fixed.symm.trans found⟩)

/-- A declaration in the retained prefix keeps its original column and
assignment, even if another marker later in the matrix is copied. -/
theorem Earlier.inPrefix {source : NameSource I} {η : Env I [] F} {marker}
    (old : Earlier source η marker) {a : ValidArray} (c : ExpansionContext a) (before : marker < c.parentColumn) :
    Item1RankedReference.copyColumn c 1 marker = marker ∧ (copyNames source c).env η = η := by
  refine ⟨if_pos before,?_⟩
  apply Env.ext
  · intro _ v; cases v
  · intro s v; cases s with
    | num => rfl
    | set => exact fixedName source c (fun i eq => Nat.lt_trans (old v i eq) before)

/-- Opening at the current marker retains the payload's public type after
earlier coherent relocations of the declaration. -/
theorem Earlier.payloadFixed {source : NameSource I} {η : Env I [] F} {marker}
    (old : Earlier source η marker) (φ : OpenFormula sig (N::F))
    {a : ValidArray} (c : ExpansionContext a) (pivot : c.parentColumn = marker) (n : I.Carrier N) :
    (copyNames source c).ty (readTy φ (η.pushFree n)) = readTy φ (η.pushFree n) := by
  apply (copyNames source c).fixedPublicType
  · intro v; cases v
  · intro p
    cases p with
    | there p => exact fixedName source c (fun i h => pivot ▸ old p i h)

end Item1IntrinsicMarkerParameters
