import Z2BM4.Source.IntrinsicDescriptor

namespace Item1IntrinsicComprehensionLeaf

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicQuantified

variable {I : Structure sig}

abbrev iffRank (r : Nat) := arrowRow (arrowRow (arrowRow 0 r) (arrowRow (arrowRow r 0) 0)) 0

abbrev family {r} (D : I.Carrier N → Ty I r) (n : I.Carrier N) : Item1IntrinsicQuantified.Tag I := ⟨r,D n⟩

abbrev denotation {r} (D : I.Carrier N → Ty I r) (x : I.Carrier S) (n : I.Carrier N) := iffTy (mem n x) (family D n)

abbrev allRows {r} (D : I.Carrier N → Ty I r) (x : I.Carrier S) := univ N (iffRank r) (fun n => (denotation D x n).2)

abbrev existsSet {r} (D : I.Carrier N → Ty I r) : Item1IntrinsicQuantified.Tag I := exist S (iffRank r + 2) (fun x => (allRows D x).2)

private abbrev Cmd := Item1IntrinsicDescriptor.Code

private abbrev ExtTag := Item1IntrinsicDescriptor.Tag

abbrev B (t : Item1IntrinsicQuantified.Tag I) : ExtTag I := .base t

abbrev authority {r} (D : I.Carrier N → Ty I r) (Y : I.Carrier S) : ExtTag I := .marker Y r D

local macro "budget" : tactic =>
  `(tactic| (simp only [Item1IntrinsicDescriptor.row, B, authority, family, denotation, allRows, existsSet,
      iffRank, iffTy, pair, exist, univ, kont, proc, neg, bot, mem, arrowRow] at * <;> omega))

private def ret {Γ : List (ExtTag I)} {V d} (A : Item1IntrinsicQuantified.Tag I)
    (fits : (kont A).1 ≤ V) (k : Var Γ (B (kont A))) (v : Var Γ (B A)) : Cmd I V Γ d :=
  .call (t := B (kont A)) fits k () (.cons v .nil)

private def app {Γ : List (ExtTag I)} {V d} (A C : Item1IntrinsicQuantified.Tag I)
    (fits : (proc A C).1 ≤ V) (f : Var Γ (B (proc A C))) (v : Var Γ (B A)) (k : Var Γ (B (kont C))) : Cmd I V Γ d :=
  .call (t := B (proc A C)) fits f () (.cons v (.cons k .nil))

private def pairValue {V d Γ r} (D : I.Carrier N → Ty I r) (wide : r+20 ≤ V) (room : 3 ≤ d) (x : I.Carrier S) (n : I.Carrier N)
    (left : Var Γ (B (proc (mem n x) (family D n)))) (right : Var Γ (B (proc (family D n) (mem n x))))
    (k : Var Γ (B (kont (denotation D x n)))) : Cmd I V Γ d := by
  let A := proc (mem n x) (family D n)
  let C := proc (family D n) (mem n x)
  let H := proc A (neg C)
  cases d with
  | zero => omega
  | succ d =>
    apply Item1IntrinsicDescriptor.Code.alloc (t := B (denotation D x n)) (e := 1) (by omega) (by budget) (by trivial)
      (.cons left (.cons right .nil))
    · intro _
      change Cmd I V [B H,B (kont bot),B A,B C] 1
      apply Item1IntrinsicDescriptor.Code.alloc (t := B (kont (neg C))) (e := 0) (by decide) (by dsimp [C]; budget) (by trivial)
        (.cons (⟨3,rfl⟩ : Var _ (B C)) (.cons (⟨1,rfl⟩ : Var _ (B (kont bot))) .nil))
      · intro _
        exact app C bot (by dsimp [C]; budget) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
      · exact app A (neg C) (by dsimp [A,C]; budget) ⟨1,rfl⟩ ⟨3,rfl⟩ .newest
    · exact ret _ (by budget) k.weaken .newest

private def witness {V d Γ r} (D : I.Carrier N → Ty I r) (wide : r+20 ≤ V) (room : 3 ≤ d) (x : I.Carrier S)
    (available : Var Γ (B (allRows D x))) (k : Var Γ (B (kont (existsSet D)))) : Cmd I V Γ d := by
  let T := allRows D x
  let H : Item1IntrinsicQuantified.Tag I := univ S (arrowRow (iffRank r + 2) 0) (fun y => (neg (allRows D y)).2)
  cases d with
  | zero => omega
  | succ d =>
    apply Item1IntrinsicDescriptor.Code.alloc (t := B (existsSet D)) (e := 1) (by omega) (by budget) (by trivial) (.cons available .nil)
    · intro _
      change Cmd I V [B H,B (kont bot),B T] 1
      apply Item1IntrinsicDescriptor.Code.alloc (t := B (kont (neg T))) (e := 0) (by decide) (by dsimp [T]; budget) (by trivial)
        (.cons (⟨2,rfl⟩ : Var _ (B T)) (.cons (⟨1,rfl⟩ : Var _ (B (kont bot))) .nil))
      · intro _
        exact app T bot (by dsimp [T]; budget) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
      · exact .call (t := B H) (by dsimp [H]; budget) ⟨1,rfl⟩ x (.cons .newest .nil)
    · exact ret _ (by budget) k.weaken .newest

/-- Unpack returns the supplied predicate payload to the caller. -/
def eliminate {V r} (D : I.Carrier N → Ty I r) (wide : r+20 ≤ V) (Y : I.Carrier S) (n : I.Carrier N) :
    Cmd I V [B (mem n Y),B (kont (family D n)),authority D Y] 0 :=
  .unpack (Y := Y) (r := r) (D := D) (by omega) n ⟨2,rfl⟩ .newest ⟨1,rfl⟩

/-- The converse saves the supplied argument under the same private marker. -/
def introduce {V r} (D : I.Carrier N → Ty I r) (wide : r+20 ≤ V) (Y : I.Carrier S) (n : I.Carrier N) :
    Cmd I V [B (family D n),B (kont (mem n Y)),authority D Y] 1 :=
  .pack (Y := Y) (r := r) (D := D) (by omega) n ⟨2,rfl⟩ .newest (ret _ (by budget) ⟨2,rfl⟩ .newest)

private def biconditional {V r} (D : I.Carrier N → Ty I r) (wide : r+20 ≤ V) (Y : I.Carrier S) (n : I.Carrier N) :
    Cmd I V [B (kont (denotation D Y n)),authority D Y] 5 := by
  apply Item1IntrinsicDescriptor.Code.alloc (t := B (proc (mem n Y) (family D n))) (e := 0) (by decide) (by budget) (by trivial)
    (.cons (⟨1,rfl⟩ : Var _ (authority D Y)) .nil)
  · intro _; exact eliminate D wide Y n
  · apply Item1IntrinsicDescriptor.Code.alloc (t := B (proc (family D n) (mem n Y))) (e := 1) (by decide) (by budget) (by trivial)
      (.cons (⟨2,rfl⟩ : Var _ (authority D Y)) .nil)
    · intro _; exact introduce D wide Y n
    · exact pairValue D wide (by decide) Y n ⟨1,rfl⟩ .newest ⟨2,rfl⟩

/-- Open a fresh descriptor with the numeral still formal. Its sole captured
reference is the private marker. The public witness is the generated name. -/
def schema {V d Γ r} (D : I.Carrier N → Ty I r) (wide : r+20 ≤ V) (fuel : 20 ≤ d) (k : Var Γ (B (kont (existsSet D)))) : Cmd I V Γ d := by
  cases d with
  | zero => omega
  | succ d =>
    apply Item1IntrinsicDescriptor.Code.fresh r D (by omega)
    intro Y
    cases d with
    | zero => omega
    | succ d =>
      apply Item1IntrinsicDescriptor.Code.alloc (t := B (allRows D Y)) (e := 5) (by omega) (by budget) (by trivial)
        (.cons (Var.newest (Γ := Γ) (A := authority D Y)) .nil)
      · intro n; exact biconditional D wide Y n
      · exact witness D wide (by omega) Y .newest k.weaken.weaken

private theorem readIff {B F} (a b : Formula sig B F) (η : Env I B F) :
    read (.iff a b) η = iffTy (read a η) (read b η) := rfl

/-- The descriptor closes over the source assignment and excludes the
fresh witness slot. Specialization thus reuses the original parameter
assignment at every numeral, including for a body with set quantifiers. -/
theorem sourceType {F : SortContext sig} (φ : OpenFormula sig (N::F)) (η : Env I [] F) :
    read (Item1Comprehension.comprehension language.toMembership φ) η =
      existsSet (fun n => readTy φ (η.pushFree n)) := by
  apply exist_congr
  intro Y
  apply univ_congr
  intro n
  let η' := (η.pushBound Y).pushBound n
  change read (.iff _ (Formula.substitute _ φ)) η' = iffTy (mem n Y) (read φ (η.pushFree n))
  rw [readIff]
  change iffTy (mem n Y) _ = _
  apply congrArg (iffTy (mem n Y))
  rw [read_substitute]
  apply congrArg (read φ)
  apply Env.ext
  · intro _ i; cases i
  · intro _ i; cases i <;> rfl

def source {F : SortContext sig} (φ : OpenFormula sig (N::F)) (η : Env I [] F)
    {V d Γ} (wide : rank φ + 20 ≤ V) (fuel : 20 ≤ d)
    (k : Var Γ (B (kont (read (Item1Comprehension.comprehension language.toMembership φ) η)))) :
    Cmd I V Γ d := schema (fun n => readTy φ (η.pushFree n)) wide fuel ((sourceType φ η) ▸ k)

/-- A source producer with one syntactic bound in every structure and assignment. -/
structure Emitter {F : SortContext sig} (a : OpenFormula sig F) where
  bound : Nat
  emit (I : Structure sig) (η : Env I [] F) (V d : Nat) : bound ≤ V → bound ≤ d →
    {Γ : List (ExtTag I)} → Var Γ (B (kont (read a η))) → Cmd I V Γ d

def generalize {F s} {a : OpenFormula sig (s::F)} (producer : Emitter a) :
    Emitter (a.forallFreeTop s) where
  bound := producer.bound + rank a + 5
  emit I η V d cap fuel Γ k := by
    rw [read_all] at k
    cases d with
    | zero => omega
    | succ d =>
      let A := univ s (rank a) (fun x => readTy a (η.pushFree x))
      apply Item1IntrinsicDescriptor.Code.alloc (t := B A) (e := producer.bound) (by omega)
        (by change rank a + 2 ≤ V; omega) (by trivial) .nil
      · intro x; exact producer.emit I (η.pushFree x) V producer.bound (by omega) (by omega) .newest
      · exact ret A (by change (rank a + 2) + 1 ≤ V; omega) k.weaken .newest

def close : {F : SortContext sig} → (a : OpenFormula sig F) → Emitter a →
    Emitter (Metatheory.Formula.forall_close a)
  | List.nil, _, producer => producer
  | s :: _, a, producer => close (a.forallFreeTop s) (generalize producer)

abbrev sentence {F} (φ : OpenFormula sig (N::F)) : Sentence sig :=
  Metatheory.Formula.forall_close (Item1Comprehension.comprehension language.toMembership φ)

/-- Universally close every free number or set parameter of the theory leaf. -/
def closed {F} (φ : OpenFormula sig (N::F)) : Emitter (sentence φ) :=
  close (Item1Comprehension.comprehension language.toMembership φ) {
    bound := rank φ + 20
    emit := fun _ η _ _ cap fuel _ k => source φ η cap (by omega) k }

private theorem readSentence {F} (a : Sentence sig) (η : Env I [] F) :
    read (Formula.fromSentence a) η = read a (Env.empty (M := I)) := by
  cases F with
  | nil => rw [Env.empty_unique η]; rfl
  | cons s F =>
    let τ : Substitution sig [] [] [] (s::F) :=
      .map VariableSubstitution.boundId (VariableSubstitution.of_renaming VariableRenaming.empty)
    have same : Formula.fromSentence (free := s::F) a = a.substitute τ :=
      (Formula.substituteMapped_of_renaming VariableRenaming.empty a).symm
    rw [same,read_substitute,Env.empty_unique (η.pullback τ)]

/-- Assemble the exact Z₂ theory leaf with the same bound in any Hilbert
free context, independently of the run-time choice of witness. -/
def closedSource {F G} (φ : OpenFormula sig (N::F)) :
    Emitter (Formula.fromSentence (free := G) (sentence φ)) where
  bound := (closed φ).bound
  emit I η V d cap fuel Γ k := by
    rw [readSentence] at k
    exact (closed φ).emit I Env.empty V d cap fuel k

end Item1IntrinsicComprehensionLeaf
