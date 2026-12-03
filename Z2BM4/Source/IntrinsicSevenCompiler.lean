import Z2BM4.Source.IntrinsicStoredSource
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Core

namespace Item1IntrinsicSevenCompiler

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified (read rank readTy proc kont univ)

open Item1IntrinsicDescriptor (Code Tag)

open Item1IntrinsicSourceTree (Sourced)

variable {I : Structure sig} {F G : SortContext sig}

abbrev Cmd (I : Structure sig) (V : Nat) (Γ : List (Tag I)) (d : Nat) :=
  {c : Code I V Γ d // Sourced c}

structure Producer (I : Structure sig) (A : OpenFormula sig F) where
  bound : Nat
  emit (η : Env I [] F) (V d : Nat) : bound ≤ V → bound ≤ d →
    {Γ : List (Tag I)} → Var Γ (.base (kont (read A η))) → Cmd I V Γ d

abbrev Hypotheses (I : Structure sig) (F : SortContext sig) := Env I [] F → List (Tag I)

structure Open (I : Structure sig) (H : Hypotheses I F) (A : OpenFormula sig F) where
  bound : Nat
  emit (η : Env I [] F) (V d : Nat) : bound ≤ V → bound ≤ d →
    {Γ : List (Tag I)} → Vars Γ (H η) → Var Γ (.base (kont (read A η))) → Cmd I V Γ d

def Producer.openIn {A : OpenFormula sig F} (p : Producer I A) (H : Hypotheses I F) : Open I H A :=
  ⟨p.bound,fun η V d cap fuel {_} _ k => p.emit η V d cap fuel k⟩

def Open.closed {A : OpenFormula sig F} (p : Open I (fun _ => []) A) : Producer I A :=
  ⟨p.bound,fun η V d cap fuel {_} k => p.emit η V d cap fuel .nil k⟩

variable {H : Hypotheses I F} {A B : OpenFormula sig F}

private def ret {Γ V d} {a : Item1IntrinsicQuantified.Tag I} (fits : a.1+1 ≤ V)
    (k : Var Γ (.base (kont a))) (x : Var Γ (.base a)) : Cmd I V Γ d :=
  ⟨.call (t := .base (kont a)) fits k () (.cons x .nil), trivial⟩

private def applyTo {Γ V d} (a b : Item1IntrinsicQuantified.Tag I) (fits : (proc a b).1 ≤ V)
    (f : Var Γ (.base (proc a b))) (x : Var Γ (.base a)) (k : Var Γ (.base (kont b))) : Cmd I V Γ d :=
  ⟨.call (t := .base (proc a b)) fits f () (.cons x (.cons k .nil)),trivial⟩

private def save {Γ caps V d e} {t : Tag I} (grade : e ≤ d) (wide : Item1IntrinsicDescriptor.row t ≤ V)
    (kind : Item1IntrinsicDescriptor.Ordinary t) (captures : Vars Γ caps)
    (body : (p : Item1IntrinsicDescriptor.Param t) → Cmd I V (Item1IntrinsicDescriptor.args t p ++ caps) e)
    (after : Cmd I V (t::Γ) d) : Cmd I V Γ (d+1) :=
  ⟨.alloc grade wide kind captures (fun p => (body p).val) after.val,fun p => (body p).property,after.property⟩

/-- Install the consumer of the function first. Its body installs the
consumer of the argument, where both the function and the caller are in scope. -/
def mp (x : Open I H A) (f : Open I H (A.imp B)) : Open I H B where
  bound := x.bound + f.bound + rank A + rank (A.imp B) + 4
  emit η V d cap fuel Γ refs k := by
    cases d with
    | zero => omega
    | succ d =>
      let a := read A η
      let b := read B η
      let fn := proc a b
      apply save (t := .base (kont fn)) (e := x.bound+1) (by omega)
        (by change rank (A.imp B)+1 ≤ V; omega) trivial (.cons k refs)
      · intro _
        change Cmd I V (.base fn :: .base (kont b) :: H η) (x.bound+1)
        apply save (t := .base (kont a)) (e := 0) (by omega)
          (by change rank A+1 ≤ V; omega) trivial
          (.cons (Var.newest (A := .base fn)) (.cons (Var.newest (A := .base (kont b))).weaken .nil))
        · intro _
          exact applyTo a b (by change rank (A.imp B) ≤ V; omega) ⟨1,rfl⟩ .newest ⟨2,rfl⟩
        · exact x.emit η V x.bound (by omega) (Nat.le_refl _)
            (Vars.id (H η)).weaken.weaken.weaken .newest
      · exact f.emit η V d (by omega) (by omega) refs.weaken .newest

/-- The hypotheses are available at every bound argument. Only the
assignment changes when the stored universal closure is entered. -/
def generalize {s} {a : OpenFormula sig (s::F)} {H' : Hypotheses I (s::F)}
    (p : Open I H' a) (same : ∀ η x, H' (η.pushFree x) = H η) :
    Open I H (a.forallFreeTop s) where
  bound := p.bound + rank a + 5
  emit η V d cap fuel Γ refs k := by
    rw [Item1IntrinsicQuantified.read_all] at k
    cases d with
    | zero => omega
    | succ d =>
      let u := univ s (rank a) (fun x => readTy a (η.pushFree x))
      apply save (t := .base u) (e := p.bound) (by omega) (by change rank a+2 ≤ V; omega) trivial refs
      · intro x
        exact p.emit (η.pushFree x) V p.bound (by omega) (Nat.le_refl _)
          ((same η x).symm ▸ (Vars.id (H η)).weaken) .newest
      · exact ret (a := u) (by change rank a+2+1 ≤ V; omega) k.weaken .newest

def substitute (σ : VariableSubstitution sig F [] G) (p : Open I H A) :
    Open I (fun η => H (η.pullback (Substitution.free_map σ))) (A.substituteFree σ) where
  bound := p.bound
  emit η V d cap fuel Γ refs k := by
    rw [Formula.substituteFree,Item1IntrinsicQuantified.read_substitute] at k
    exact p.emit _ V d cap fuel refs k

noncomputable def strengthen {s} {H' : Hypotheses I (s::F)} (p : Open I H' (A.weakenFree s))
    (same : ∀ η x, H' (η.pushFree x) = H η) : Open I H A where
  bound := p.bound
  emit η V d cap fuel Γ refs k := by
    let x := Classical.choice (I.nonempty s)
    exact p.emit (η.pushFree x) V d cap fuel ((same η x).symm ▸ refs)
      ((Item1IntrinsicQuantified.read_weaken A η x) ▸ k)

def comprehension (φ : OpenFormula sig (Item1IntrinsicQuantified.N::F)) :
    Producer I (Formula.fromSentence (free := G) (Metatheory.Formula.forall_close
      (Item1Comprehension.comprehension language.toMembership φ))) := by
  let p := Item1IntrinsicComprehensionLeaf.closedSource (G := G) φ
  exact ⟨p.bound,fun η V d cap fuel {Γ} k =>
    ⟨p.emit I η V d cap fuel k,Item1IntrinsicStoredSource.closedSourceSourced φ I η V d cap fuel Γ k⟩⟩

/-- Leaf certificates are required only for occurrences in this derivation.
The imported Hilbert tree tracks free variable sorts. Its theory axioms may
also draw upon a fixed list of formal hypotheses supplied by the caller. -/
def Leaves {T : Theory sig} (I : Structure sig) (locals : List (Tag I)) :
    {F : SortContext sig} → {A : OpenFormula sig F} → HilbertDerivation T F A → Type
  | _,A,.logical_axiom _ => Open I (fun _ => locals) A
  | _,_,@HilbertDerivation.theory_axiom _ _ F sentence _ => Open I (fun _ => locals) (Formula.fromSentence (free := F) sentence)
  | _,_,.modus_ponens x f => Leaves I locals x × Leaves I locals f
  | _,_,.forall_generalization p | _,_,.free_strengthening p | _,_,.free_substitution _ p => Leaves I locals p

noncomputable def compile {T : Theory sig} (locals : List (Tag I)) :
    {F : SortContext sig} → {A : OpenFormula sig F} → (D : HilbertDerivation T F A) →
      Leaves I locals D → Open I (fun _ => locals) A
  | _,_,.logical_axiom _,leaf => leaf
  | _,_,.theory_axiom _,leaf => leaf
  | _,_,.modus_ponens x f,covered => mp (compile locals x covered.1) (compile locals f covered.2)
  | _,_,.forall_generalization p,covered => generalize (compile locals p covered) (fun _ _ => rfl)
  | _,_,.free_substitution σ p,covered => substitute σ (compile locals p covered)
  | _,_,.free_strengthening p,covered => strengthen (compile locals p covered) (fun _ _ => rfl)

end Item1IntrinsicSevenCompiler
