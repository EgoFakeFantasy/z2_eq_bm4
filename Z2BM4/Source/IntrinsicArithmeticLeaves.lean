import Z2BM4.Source.ComparisonEvidence
import Z2BM4.Source.IntrinsicRegular

namespace Item1IntrinsicArithmeticLeaves

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicQuantified

open Item1IntrinsicCode (Var Vars)

variable {I : Structure sig} {B F : SortContext sig}

def truth : {r : Nat} → Ty I r → Prop
  | _,.bot => False
  | _,.mem n x => I.relInterp () (.cons n (.cons x .nil))
  | _,.eqv x y => x = y
  | _,.kont a => ¬ truth a
  | _,.proc a b => truth a → truth b
  | _,.all _ a => ∀ x, truth (a x)

def Pure : {r : Nat} → Ty I r → Prop
  | _,.bot | _,.eqv .. => True
  | _,.mem .. => False
  | _,.kont a => Pure a
  | _,.proc a b => Pure a ∧ Pure b
  | _,.all _ a => ∀ x, Pure (a x)

def limit (r : Nat) := 3*r+2

structure Signed (a : Tag I) where
  positive : truth a.2 → ∀ {Γ V d}, limit a.1 ≤ V → limit a.1 ≤ d →
    Var Γ (kont a) → Code I V Γ d
  negative : (¬ truth a.2) → ∀ {Γ V d}, limit a.1 ≤ V → limit a.1 ≤ d →
    Var Γ a → Code I V Γ d

local macro "pay" : tactic =>
  `(tactic| first | assumption | (simp +zetaDelta only [limit,arrowRow,kont,bot,proc,univ] at * <;> omega))

open Item1IntrinsicRegular (Regular base)

private abbrev CertifiedCode (I : Structure sig) (V : Nat) (Γ : List (Tag I)) (d : Nat) :=
  {code : Code I V Γ d // Regular code}

private def certifiedCall {Γ V d t} (fits : t.1 ≤ V) (f : Var Γ t) (p : Param t)
    (xs : Vars Γ (args t p)) : CertifiedCode I V Γ d := ⟨.call fits f p xs,trivial⟩

private def certifiedAlloc {Γ Δ V d e t} (ordinary : Item1IntrinsicDescriptor.Ordinary (base t))
    (grade : e ≤ d) (fits : t.1 ≤ V) (refs : Vars Γ Δ)
    (body : (p : Param t) → CertifiedCode I V (args t p ++ Δ) e)
    (next : CertifiedCode I V (t::Γ) d) : CertifiedCode I V Γ (d+1) :=
  ⟨.alloc grade fits refs (fun p => (body p).1) next.1,ordinary,fun p => (body p).2,next.2⟩

private structure CertifiedSigned (a : Tag I) where
  positive : truth a.2 → ∀ {Γ V d}, limit a.1 ≤ V → limit a.1 ≤ d →
    Var Γ (kont a) → CertifiedCode I V Γ d
  negative : (¬ truth a.2) → ∀ {Γ V d}, limit a.1 ≤ V → limit a.1 ≤ d →
    Var Γ a → CertifiedCode I V Γ d

private noncomputable def signedRegular {r : Nat} (t : Ty I r) (pure : Pure t) : CertifiedSigned ⟨_,t⟩ := by
  classical
  induction t with
  | bot =>
    constructor
    · exact False.elim
    · intro _ Γ V d cap enough f
      exact certifiedCall (t := bot) (by pay) f () .nil
  | mem => exact pure.elim
  | eqv x y =>
    constructor
    · intro equal Γ V d cap enough k
      cases d with
      | zero => simp [limit] at enough
      | succ d =>
        apply certifiedAlloc (t := eqv x y) (e := 0) trivial (by omega) (by pay) .nil
        · intro different
          exact (different.down equal).elim
        · exact certifiedCall (t := kont (eqv x y)) (by pay) k.weaken () (.cons .newest .nil)
    · intro different Γ V d cap enough eq
      exact certifiedCall (by pay) eq ⟨different⟩ .nil
  | @kont r a ih =>
    let A : Tag I := ⟨r,a⟩
    have old := ih pure
    constructor
    · intro deny Γ V d cap enough k
      cases d with
      | zero => simp [limit] at enough
      | succ d =>
        apply certifiedAlloc (t := kont A) (e := limit r) trivial (by pay) (by pay) .nil
        · intro _
          exact old.negative deny (by pay) (Nat.le_refl _) .newest
        · exact certifiedCall (t := kont (kont A)) (by pay) k.weaken () (.cons .newest .nil)
    · intro deny Γ V d cap enough f
      have yes : truth a := Classical.byContradiction deny
      exact old.positive yes (by pay) (by pay) f
  | @proc r s a b left right =>
    let A : Tag I := ⟨r,a⟩
    let B : Tag I := ⟨s,b⟩
    have ca := left pure.1
    have cb := right pure.2
    constructor
    · intro functional Γ V d cap enough k
      cases d with
      | zero => simp [limit] at enough
      | succ d =>
        apply certifiedAlloc (t := proc A B) (e := max (limit r) (limit s)) trivial (by pay) (by pay) .nil
        · intro _
          by_cases yes : truth a
          · exact cb.positive (functional yes) (by pay) (Nat.le_max_right ..) ⟨1,rfl⟩
          · exact ca.negative yes (by pay) (Nat.le_max_left ..) .newest
        · exact certifiedCall (t := kont (proc A B)) (by pay) k.weaken () (.cons .newest .nil)
    · intro nonfunctional Γ V d cap enough f
      have yes : truth a := Classical.byContradiction fun deny => nonfunctional (fun z => (deny z).elim)
      have no : ¬truth b := fun hb => nonfunctional (fun _ => hb)
      cases d with
      | zero => simp [limit] at enough
      | succ d =>
        apply certifiedAlloc (t := kont A) (e := limit s+1) trivial (by pay) (by pay) (.cons f .nil)
        · intro _
          apply certifiedAlloc (t := kont B) (e := limit s) trivial (Nat.le_refl _) (by pay) .nil
          · intro _
            exact cb.negative no (by pay) (Nat.le_refl _) .newest
          · exact certifiedCall (t := proc A B) (by pay) ⟨2,rfl⟩ () (.cons ⟨1,rfl⟩ (.cons .newest .nil))
        · exact ca.positive yes (by pay) (by pay) .newest
  | @all sort r a ih =>
    let U := univ sort r a
    constructor
    · intro each Γ V d cap enough k
      cases d with
      | zero => simp [limit] at enough
      | succ d =>
        apply certifiedAlloc (t := U) (e := limit r) trivial (by pay) (by pay) .nil
        · intro x
          exact (ih x (pure x)).positive (each x) (by pay) (Nat.le_refl _) .newest
        · exact certifiedCall (t := kont U) (by pay) k.weaken () (.cons .newest .nil)
    · intro bad Γ V d cap enough u
      have someBad : ∃ x, ¬truth (a x) := Classical.not_forall.mp bad
      let x := Classical.choose someBad
      have refutes := Classical.choose_spec someBad
      cases d with
      | zero => simp [limit] at enough
      | succ d =>
        apply certifiedAlloc (t := kont ⟨r,a x⟩) (e := limit r) trivial (by pay) (by pay) .nil
        · intro _
          exact (ih x (pure x)).negative refutes (by pay) (Nat.le_refl _) .newest
        · exact certifiedCall (t := U) (by pay) u.weaken x (.cons .newest .nil)

noncomputable def signed {r} (t : Ty I r) (pure : Pure t) : Signed ⟨_,t⟩ where
  positive h _ _ _ cap fuel k := ((signedRegular t pure).positive h cap fuel k).1
  negative h _ _ _ cap fuel x := ((signedRegular t pure).negative h cap fuel x).1

abbrev Arithmetic {B F} (a : Formula sig B F) :=
  Item1ComparisonEvidence.Supported (· = N) (fun _ => False) a

private theorem pureRead (a : Formula sig B F) (ok : Arithmetic a) (η : Env I B F) :
    Pure (readTy a η) := by
  induction a with
  | truth | falsum | equal => simp [readTy,Pure]
  | rel => exact ok.elim
  | neg a ih => exact ⟨ih ok _,trivial⟩
  | imp a b left right => exact ⟨left ok.1 _,right ok.2 _⟩
  | conj a b left right => exact ⟨⟨left ok.1 _,right ok.2 _,trivial⟩,trivial⟩
  | disj a b left right => exact ⟨⟨left ok.1 _,trivial⟩,⟨right ok.2 _,trivial⟩,trivial⟩
  | iff a b left right =>
    have x := left ok.1 η
    have y := right ok.2 η
    exact ⟨⟨⟨x,y⟩,⟨y,x⟩,trivial⟩,trivial⟩
  | forallE s a ih => exact fun x => ih ok.2 (η.pushBound x)
  | existsE s a ih => exact ⟨fun x => ⟨ih ok.2 (η.pushBound x),trivial⟩,trivial⟩

private theorem truthRead (a : Formula sig B F) (ok : Arithmetic a) (η : Env I B F) :
    truth (readTy a η) ↔ a.satisfies η := by
  classical
  induction a with
  | truth | falsum | equal => simp [readTy,truth,Formula.satisfies]
  | rel => exact ok.elim
  | neg a ih =>
    change (truth (readTy a η) → False) ↔ ¬ a.satisfies η
    rw [ih ok]
  | imp a b left right =>
    change (truth (readTy a η) → truth (readTy b η)) ↔ (a.satisfies η → b.satisfies η)
    rw [left ok.1,right ok.2]
  | conj a b left right =>
    change (¬ (truth (readTy a η) → ¬truth (readTy b η))) ↔ a.satisfies η ∧ b.satisfies η
    rw [left ok.1,right ok.2]; simp
  | disj a b left right =>
    change ((¬truth (readTy a η)) → ¬¬truth (readTy b η)) ↔ a.satisfies η ∨ b.satisfies η
    rw [left ok.1,right ok.2]; simp [Classical.or_iff_not_imp_left]
  | iff a b left right =>
    change (¬ ((truth (readTy a η) → truth (readTy b η)) → ¬ (truth (readTy b η) → truth (readTy a η)))) ↔
      (a.satisfies η ↔ b.satisfies η)
    rw [left ok.1,right ok.2]; simp [iff_iff_implies_and_implies]
  | forallE s a ih =>
    exact forall_congr' (fun x => ih ok.2 (η.pushBound x))
  | existsE s a ih =>
    change (¬∀ x, ¬truth (readTy a (η.pushBound x))) ↔ ∃ x, a.satisfies (η.pushBound x)
    simp only [ih ok.2,Classical.not_forall,Classical.not_not]

/-- The signed arithmetic evidence is fixed at each actual parameter
assignment. Its cap and its saved grades' upper bound depend only on syntax. -/
noncomputable def certified (a : Formula sig B F) (ok : Arithmetic a) (η : Env I B F) :
    Signed (read a η) := signed _ (pureRead a ok η)

noncomputable def positiveRegular (a : Formula sig B F) (ok : Arithmetic a) (η : Env I B F)
    (yes : a.satisfies η) {Γ V d} (cap : limit (rank a) ≤ V) (fuel : limit (rank a) ≤ d)
    (k : Var Γ (kont (read a η))) : {code : Code I V Γ d // Regular code} :=
  (signedRegular _ (pureRead a ok η)).positive ((truthRead a ok η).mpr yes) cap fuel k

private theorem readSentence (a : Sentence sig) (η : Env I [] F) :
    read (Formula.fromSentence a) η = read a (Env.empty (M := I)) := by
  cases F with
  | nil => rw [Env.empty_unique η]; rfl
  | cons s F =>
    let τ : Substitution sig [] [] [] (s::F) :=
      .map VariableSubstitution.boundId (VariableSubstitution.of_renaming VariableRenaming.empty)
    have same : Formula.fromSentence (free := s::F) a = a.substitute τ :=
      (Formula.substituteMapped_of_renaming VariableRenaming.empty a).symm
    rw [same,read_substitute,Env.empty_unique (η.pullback τ)]

/-- Both the syntax and the local fuel are uniform in the ambient free
context. The same constructor applies over any numerical interpretation
satisfying the arithmetic sentence. -/
noncomputable def sentence (a : Sentence sig) (arith : Arithmetic a)
    (valid : a.satisfies (Env.empty (M := I))) :
    ProducerAt I (Formula.fromSentence (free := F) a) where
  bound := limit (rank a)
  emit η _ _ cap enough _ k := by
    rw [readSentence] at k
    exact (certified a arith Env.empty).positive ((truthRead a arith Env.empty).mpr valid) cap enough k

noncomputable def theory {a : Sentence sig} (ax : Z2 a) (arith : Arithmetic a) :
    ProducerAt fullModel (Formula.fromSentence (free := F) a) :=
  sentence a arith (fullModel_models a ax)

theorem regularTheory {a : Sentence sig} (ax : Z2 a) (arith : Arithmetic a)
    (η : Env fullModel [] F) (V d : Nat) (cap : (theory ax arith (F := F)).bound ≤ V)
    (fuel : (theory ax arith (F := F)).bound ≤ d) {Γ} (k : Var Γ (kont (read (Formula.fromSentence a) η))) :
    Regular ((theory ax arith).emit η V d cap fuel k) := by
  exact ((signedRegular _ (pureRead a arith _)).positive _ cap fuel _).2

abbrev recognized {a : Sentence sig} (_ : Z2 a) := Arithmetic a

/-- Each of the seven arithmetic axioms passes the syntax test that selects
its executable producer. -/
theorem peano : recognized .nonzero ∧ recognized .injective ∧ recognized .predecessor ∧
    recognized .addZero ∧ recognized .addSucc ∧ recognized .mulZero ∧ recognized .mulSucc := by
  repeat' first | exact rfl | apply And.intro | trivial

end Item1IntrinsicArithmeticLeaves
