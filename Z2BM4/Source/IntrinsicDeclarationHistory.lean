import Z2BM4.Source.IntrinsicMarkerParameters

namespace Item1IntrinsicDeclarationHistory

open YesMetaZFC.BMS YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicQuantified (N readTy rank)

open Item1IntrinsicDescriptorHeap (NameSource Family)

open Item1IntrinsicMarkerParameters (Earlier)

open Item1IntrinsicCopyNames (Renaming copyNames)

open Item1RankedReference (copyColumn)

variable {I : Structure sig} {source : NameSource I}

structure Recipe (I : Structure sig) where
  free : SortContext sig
  body : OpenFormula sig (N :: free)
  assignment : Env I [] free

def Recipe.family (s : Recipe I) : Family I :=
  ⟨rank s.body, fun n => readTy s.body (s.assignment.pushFree n)⟩

def Recipe.rename (s : Recipe I) (σ : Renaming I) : Recipe I :=
  {s with assignment := σ.env s.assignment}

def renameFamily (σ : Renaming I) (f : Family I) : Family I :=
  ⟨f.1, fun n => σ.ty (f.2 n)⟩

theorem Recipe.family_rename (s : Recipe I) (σ : Renaming I) :
    (s.rename σ).family = renameFamily σ s.family := by
  apply congrArg (Sigma.mk (rank s.body))
  funext n
  change readTy s.body ((σ.env s.assignment).pushFree n) = σ.ty (readTy s.body (s.assignment.pushFree n))
  rw [σ.publicType]
  apply congrArg (readTy s.body)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

abbrev Directory (I : Structure sig) := Nat → Option (Recipe I)

def Declares (table : Directory I) (i : Nat) (f : Family I) : Prop :=
  ∃ s, table i = some s ∧ s.family = f

theorem Declares.unique {table : Directory I} {i f g} (a : Declares table i f) (b : Declares table i g) : f = g := by
  obtain ⟨s,hs,rfl⟩ := a
  obtain ⟨u,hu,rfl⟩ := b
  exact congrArg Recipe.family (Option.some.inj (hs.symm.trans hu))

def Ordered (source : NameSource I) (table : Directory I) : Prop :=
  ∀ {i s}, table i = some s → Earlier source s.assignment i

namespace Directory

def empty : Directory I := fun _ => none

def install (table : Directory I) (i : Nat) (s : Recipe I) : Directory I :=
  fun j => if j = i then some s else table j

theorem oldInstall {table : Directory I} {i s j f} (vacant : table i = none)
    (old : Declares table j f) : Declares (table.install i s) j f := by
  obtain ⟨u,h,rfl⟩ := old
  have separate : j ≠ i := fun eq => by cases eq; rw [vacant] at h; contradiction
  exact ⟨u,(if_neg separate).trans h,rfl⟩

theorem orderedInstall {table : Directory I} {i} {s : Recipe I} (old : Ordered source table)
    (scope : Earlier source s.assignment i) : Ordered source (table.install i s) := by
  intro j u hit
  by_cases same : j = i
  · subst j
    rw [install,if_pos rfl] at hit
    exact (Option.some.inj hit) ▸ scope
  · rw [install,if_neg same] at hit
    exact old hit

/-- Columns below the old active tip are retained. Between z and z+z-p
the new directory stores each recipe from the source block once. Later
columns have no registered owner in this view. -/
noncomputable def copy (source : NameSource I) (table : Directory I) {a : ValidArray}
    (c : ExpansionContext a) : Directory I := fun j =>
  if j < c.lastIndex then table j else
  if j < c.lastIndex + c.blockLength then
    (table (j-c.blockLength)).map (fun s => s.rename (copyNames source c))
  else none

theorem copyOld {table : Directory I} {a : ValidArray} (c : ExpansionContext a)
    {i} (live : i<c.lastIndex) : copy source table c i = table i := if_pos live

private theorem inBlock {a : ValidArray} (c : ExpansionContext a) {i}
    (inner : c.parentColumn ≤ i) : copyColumn c 1 i = i + c.blockLength := by
  simp only [copyColumn,if_neg (Nat.not_lt.mpr inner),ExpansionContext.copyPosition,
    ExpansionContext.copyStart,Nat.one_mul]
  omega

theorem copyRecipe {table : Directory I} (ord : Ordered source table) {a : ValidArray}
    (c : ExpansionContext a) {i s} (hit : table i = some s) (live : i<c.lastIndex) :
    copy source table c (copyColumn c 1 i) = some (s.rename (copyNames source c)) := by
  by_cases outer : i<c.parentColumn
  · obtain ⟨pos,env⟩ := (ord hit).inPrefix c outer
    rw [pos,copyOld c live,hit]
    change some s = some {s with assignment := (copyNames source c).env s.assignment}
    rw [env]
  · have addr := inBlock c (Nat.le_of_not_gt outer)
    have pos := c.blockLength_pos
    have len : c.blockLength = c.lastIndex - c.parentColumn := rfl
    rw [addr,copy,if_neg (by omega),if_pos (by omega),Nat.add_sub_cancel,hit]
    rfl

theorem copyRelocated {table : Directory I} (ord : Ordered source table) {a : ValidArray}
    (c : ExpansionContext a) {i f} (hit : Declares table i f) (live : i<c.lastIndex) :
    Declares (copy source table c) (copyColumn c 1 i) (renameFamily (copyNames source c) f) := by
  obtain ⟨s,h,rfl⟩ := hit
  exact ⟨_,copyRecipe ord c h live,s.family_rename _⟩

theorem copyRetained {table : Directory I} {a : ValidArray} (c : ExpansionContext a)
    {i f} (old : Declares table i f) (live : i<c.lastIndex) :
    Declares (copy source table c) i f := by
  obtain ⟨s,h,rfl⟩ := old
  exact ⟨s,(copyOld c live).trans h,rfl⟩

theorem orderedCopy {table : Directory I} (old : Ordered source table) {a : ValidArray}
    (c : ExpansionContext a) : Ordered source (copy source table c) := by
  intro j u hit
  by_cases retained : j < c.lastIndex
  · exact old ((copyOld c retained).symm.trans hit)
  rw [copy,if_neg retained] at hit
  split at hit
  next copied =>
    cases h : table (j-c.blockLength) with
    | none => simp [h] at hit
    | some s =>
      have hu : s.rename (copyNames source c) = u := Option.some.inj (by simpa [h] using hit)
      subst u
      have len : c.blockLength = c.lastIndex-c.parentColumn := rfl
      have pos := c.blockLength_pos
      have inner : c.parentColumn ≤ j-c.blockLength := by omega
      have index : copyColumn c 1 (j-c.blockLength) = j := (inBlock c inner).trans (by omega)
      exact index ▸ (old h).copy c (by omega)
  next => contradiction

end Directory

/-- This trace computes each directory from the preceding one. A declaration
writes a previously vacant slot. Call, return, ordinary allocation and pack
retain the live table. Opening uses its real terminal expansion context. -/
inductive Prefix (source : NameSource I) : Directory I → Type where
  | empty : Prefix source Directory.empty
  | retain {table} (prev : Prefix source table) : Prefix source table
  | fresh {table} (prev : Prefix source table) (i : Nat) (s : Recipe I)
      (unused : table i = none) (scope : Earlier source s.assignment i) :
      Prefix source (table.install i s)
  | copy {table} (prev : Prefix source table) {a : ValidArray} (c : ExpansionContext a) :
      Prefix source (Directory.copy source table c)

theorem Prefix.ordered {table : Directory I} (trace : Prefix source table) : Ordered source table := by
  induction trace with
  | empty => intro i s h; cases h
  | retain _ ih => exact ih
  | fresh _ _ _ _ scope ih => exact Directory.orderedInstall ih scope
  | copy _ c ih => exact Directory.orderedCopy ih c

/-- The table computed by any finite trace is empty beyond this bound.
The bound counts physical columns. It never enters a formula's row grade. -/
def Prefix.limit {table : Directory I} : Prefix source table → Nat
  | .empty => 0
  | .retain prev => prev.limit
  | .fresh prev i _ _ _ => max prev.limit (i+1)
  | .copy _ c => c.lastIndex + c.blockLength

theorem Prefix.vacant {table : Directory I} (trace : Prefix source table) {i} (hi : trace.limit ≤ i) :
    table i = none := by
  induction trace with
  | empty => rfl
  | retain _ ih => exact ih hi
  | fresh prev j s _ _ ih =>
    change max prev.limit (j+1) ≤ i at hi
    rw [Directory.install,if_neg (by omega : i≠j)]
    exact ih (by omega)
  | copy prev c _ =>
    change c.lastIndex+c.blockLength ≤ i at hi
    rw [Directory.copy,if_neg (by omega),if_neg (by omega)]

theorem Declares.retained {table : Directory I} {i f} (h : Declares table i f)
    (source : NameSource I) {a : ValidArray} (c : ExpansionContext a) (live : i<c.lastIndex) :
    Declares (Directory.copy source table c) i f := Directory.copyRetained c h live

end Item1IntrinsicDeclarationHistory
