import Z2BM4.Source.IntrinsicCode
import Z2BM4.Source.OpenCommandLeaves
import Z2BM4.Source.SchemaChallenge
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Core

namespace Item1IntrinsicPropositional

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1OpenCommandSyntax (Cmd)

variable {F : SortContext sig}

inductive Ty (F : SortContext sig) where
  | bot
  | atom {B : SortContext sig} (A : Formula sig B F)
  | kont (A : Ty F)
  | proc (A B : Ty F)

abbrev pair (a b : Ty F) : Ty F := .proc (.proc a (.proc b .bot)) .bot

abbrev either (a b : Ty F) : Ty F := .proc (.proc a .bot) (.proc (.proc b .bot) .bot)

def value : {B : SortContext sig} → Formula sig B F → Ty F
  | _,.falsum => .bot
  | _,.truth => .proc .bot .bot
  | _,.imp a b => .proc (value a) (value b)
  | _,.neg a => .proc (value a) .bot
  | _,.conj a b => pair (value a) (value b)
  | _,.disj a b => either (value a) (value b)
  | _,.iff a b => pair (.proc (value a) (value b)) (.proc (value b) (value a))
  | _,A => .atom A
termination_by structural _ a => a

/-- This data-valued check reconstructs nominal types for all the slots in
the established propositional templates. Closure checking considers the
receiving context before checking the saved body at the recovered type. -/
inductive Checked : List (Ty F) → Cmd → Type where
  | absurd {Γ i} (v : Var Γ .bot) (atIndex : v.index = i) : Checked Γ (.absurd i)
  | jump1 {Γ i j A} (k : Var Γ (.kont A)) (v : Var Γ A) (ki : k.index = i) (vj : v.index = j) :
      Checked Γ (.jump1 i j)
  | jump2 {Γ i j l A B} (f : Var Γ (.proc A B)) (v : Var Γ A) (k : Var Γ (.kont B))
      (fi : f.index = i) (vj : v.index = j) (kl : k.index = l) : Checked Γ (.jump2 i j l)
  | save1 {Γ body next A} (install : Checked (.kont A::Γ) next) (resume : Checked (A::Γ) body) :
      Checked Γ (.save1 body next)
  | save2 {Γ body next A B} (install : Checked (.proc A B::Γ) next)
      (resume : Checked (A::.kont B::Γ) body) : Checked Γ (.save2 body next)

/-- Every constructor here is a concrete source template. -/
def template {A : OpenFormula sig F} : HilbertBaseAxiom sig A → Option (Nat → Cmd)
  | .weakening .. | .self_implication .. => some Item1OpenCommandLeaves.weakening
  | .implication_distribution .. => some Item1OpenCommandLeaves.distribution
  | .classical .. => some Item1OpenCommandLeaves.classicalLaw
  | .contradiction .. | .negation_elimination .. => some Item1OpenCommandLeaves.contradiction
  | .explosion .. => some Item1OpenCommandLeaves.explosion
  | .case_analysis .. => some Item1OpenCommandLeaves.caseAnalysis
  | .truth_intro | .negation_intro .. => some Item1OpenCommandLeaves.identity
  | .falsum_elimination .. => some Item1OpenCommandLeaves.falsumElim
  | .conjunction_intro .. | .biconditional_intro .. => some Item1OpenCommandLeaves.andIntro
  | .conjunction_elim_left .. | .biconditional_elim_left .. => some Item1OpenCommandLeaves.andLeft
  | .conjunction_elim_right .. | .biconditional_elim_right .. => some Item1OpenCommandLeaves.andRight
  | .disjunction_intro_left .. => some Item1OpenCommandLeaves.orLeft
  | .disjunction_intro_right .. => some Item1OpenCommandLeaves.orRight
  | .disjunction_elimination .. => some Item1OpenCommandLeaves.orElim
  | _ => none

/-- Test right operands first at a call. Their known nominal tags recover
the result and domain even when the callee itself is a formal reference. -/
private abbrev check1 {Γ : List (Ty F)} {A i j} (hk : Γ[i]? = some (.kont A)) (hv : Γ[j]? = some A) :
    Checked Γ (.jump1 i j) := .jump1 ⟨i,hk⟩ ⟨j,hv⟩ rfl rfl

private abbrev check2 {Γ : List (Ty F)} {A B i j l}
    (hf : Γ[i]? = some (.proc A B)) (hv : Γ[j]? = some A) (hk : Γ[l]? = some (.kont B)) :
    Checked Γ (.jump2 i j l) := .jump2 ⟨i,hf⟩ ⟨j,hv⟩ ⟨l,hk⟩ rfl rfl rfl

private abbrev check0 {Γ : List (Ty F)} {i} (hb : Γ[i]? = some .bot) :
    Checked Γ (.absurd i) := .absurd ⟨i,hb⟩ rfl

local macro "certify" : tactic =>
  `(tactic| repeat' first
    | apply Checked.save1
    | apply Checked.save2
    | exact check2 rfl rfl rfl
    | exact check1 rfl rfl
    | exact check0 rfl)

def atRoot {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A) {q : Nat → Cmd}
    (expected : template ax = some q) : Checked [.kont (value A)] (q 0) := by
  cases ax <;> simp only [template,Option.some.injEq,reduceCtorEq] at expected <;> try contradiction
  all_goals subst q
  all_goals certify

end Item1IntrinsicPropositional
