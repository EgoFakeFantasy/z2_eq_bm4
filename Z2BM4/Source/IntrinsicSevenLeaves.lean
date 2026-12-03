import Z2BM4.Source.IntrinsicArithmeticLeaves
import Z2BM4.Source.IntrinsicLogical
import Z2BM4.Source.IntrinsicQuantifiedProof
import Z2BM4.Source.IntrinsicSevenCompiler

namespace Item1IntrinsicSevenLeaves

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified

open Item1IntrinsicSourceTree (Sourced)

variable {I : Structure sig} {V d : Nat} {F : SortContext sig}

open Item1IntrinsicRegular (base Regular)

abbrev Output (I : Structure sig) (V : Nat) (Γ : List (Item1IntrinsicDescriptor.Tag I)) (d : Nat) :=
  {code : Item1IntrinsicDescriptor.Code I V Γ d // Sourced code}

private def atBase {Γ : List (Tag I)} {a} (x : Var Γ a) : Var (Γ.map base) (base a) :=
  ⟨x.index,by simp [List.getElem?_map,x.slot]⟩

private def mapRefs {Γ : List (Tag I)} {Θ : List (Item1IntrinsicDescriptor.Tag I)}
    (bind : ∀ {a}, Var Γ a → Var Θ (base a)) :
    {Δ : List (Tag I)} → Vars Γ Δ → Vars Θ (Δ.map base)
  | _,.nil => .nil
  | _,.cons x xs => .cons (bind x) (mapRefs bind xs)

private def extend {Γ : List (Tag I)} {Θ : List (Item1IntrinsicDescriptor.Tag I)} {t : Tag I}
    (bind : ∀ {a}, Var Γ a → Var Θ (base a)) {a} (x : Var (t::Γ) a) : Var (base t::Θ) (base a) := by
  obtain ⟨n,h⟩ := x
  cases n with
  | zero => cases h; exact .newest
  | succ n => exact (bind ⟨n,h⟩).weaken

/-- Each operand is lowered to precisely the reference supplied by the formal
assignment. A callback body uses the assignment for its arguments and captures. -/
noncomputable def lower {Γ : List (Tag I)} (code : Code I V Γ d) (ok : Regular code)
    {Θ : List (Item1IntrinsicDescriptor.Tag I)} (bind : ∀ {a}, Var Γ a → Var Θ (base a)) :
    Output I V Θ d := by
  induction code generalizing Θ with
  | call cap f p xs => exact ⟨.call (t := base _) cap (bind f) p (mapRefs bind xs),trivial⟩
  | @alloc Γ Δ t d e grade cap refs body next ready follow =>
    have branch (p : Param t) : Output I V ((args t p).map base ++ Δ.map base) e :=
      ready p (ok.2.1 p) (fun x => List.map_append ▸ atBase x)
    let rest := follow ok.2.2 (fun x => extend bind x)
    exact ⟨.alloc (t := base t) grade cap ok.1 (mapRefs bind refs) (fun p => (branch p).1) rest.1,
      fun p => (branch p).2,rest.2⟩

private def one {Γ : List (Item1IntrinsicDescriptor.Tag I)} {a}
    (v : Var Γ (base a)) {b} (x : Var [a] b) : Var Γ (base b) :=
  (Vars.cons v .nil).get (atBase x)

private noncomputable def fromProducer {A : OpenFormula sig F} (p : Producer A)
    (safe : ∀ (η : Env I [] F) V d (cap : p.bound ≤ V) (fuel : p.bound ≤ d),
      Regular (p.emit I η V d cap fuel (Var.newest (Γ := [])))) :
    Item1IntrinsicSevenCompiler.Producer I A where
  bound := p.bound
  emit η V d cap fuel _ k :=
    lower _ (safe η V d cap fuel) (fun x => one k x)

/-- Every base axiom is executable under the same formal continuation
interface, for number and set binders and arbitrary instances of its parameters. -/
noncomputable def logical {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A) :
    Item1IntrinsicSevenCompiler.Producer I A := by
  cases found : Item1IntrinsicPropositional.template ax with
  | some q =>
    exact fromProducer (Item1IntrinsicQuantifiedProof.proposition ax found)
      (fun η V d cap fuel => Item1IntrinsicQuantifiedProof.regularProposition ax found η V d cap fuel _)
  | none =>
    have other : Item1PeirceSource.propositional ax = false := by
      cases ax <;> first | rfl | cases found
    exact fromProducer (Item1IntrinsicLogical.logical ax other)
      (fun η V d cap fuel => Item1IntrinsicLogical.regularLogical ax other η V d cap fuel _)

open Item1IntrinsicArithmeticLeaves (Arithmetic limit)

/-- The pure arithmetic truth and refutation programs use ordinary allocations
only and hence run in the descriptor machine at the original syntactic bound. -/
noncomputable def arithmeticPositive {B} (a : Formula sig B F) (ok : Arithmetic a)
    (η : Env I B F) (yes : a.satisfies η) (cap : limit (rank a) ≤ V)
    (enough : limit (rank a) ≤ d) {Γ} (k : Var Γ (base (kont (read a η)))) :
    Output I V Γ d :=
  let emitted := Item1IntrinsicArithmeticLeaves.positiveRegular a ok η yes cap enough (Var.newest (Γ := []))
  lower emitted.1 emitted.2 (fun x => one k x)

/-- The common source-pure producer for all seven recognized arithmetic axioms. -/
noncomputable def arithmetic {a : Sentence sig} (ax : Z2 a) (ok : Arithmetic a) :
    Item1IntrinsicSevenCompiler.Producer fullModel (Formula.fromSentence (free := F) a) where
  bound := limit (rank a)
  emit η V d cap enough _ k := lower _
    (Item1IntrinsicArithmeticLeaves.regularTheory ax ok η V d cap enough (Var.newest (Γ := [])))
    (fun x => one k x)

end Item1IntrinsicSevenLeaves
