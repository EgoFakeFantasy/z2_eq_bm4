import Z2BM4.Converse.CertificateSyntax

/-! Compile the arithmetic certificate test into the two-sorted Hilbert syntax.
Binders in a test receive fresh numerical names before its de Bruijn translation. -/
namespace Z2BM4.CertificateSyntax
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N NT)
open DiagramColumns (Num zero succ below pair)
universe u
variable {M : Structure.{0,0,0,u} sig}

namespace Language
inductive Expr
  | var (index : Nat)
  | zero
  | succ (x : Expr)
  | pair (x y : Expr)

inductive Pred
  | eq (x y : Expr)
  | lt (x y : Expr)
  | beta (w i x : Expr)
  | conj (p q : Pred)
  | disj (p q : Pred)
  | imp (p q : Pred)
  | all (i : Nat) (p : Pred)
  | ex (i : Nat) (p : Pred)

private def update {α : Type u} (env : Nat → α) (i : Nat) (x : α) (j : Nat) := if j=i then x else env j

def Expr.val (env : Nat → Num M) : Expr → Num M
  | .var i => env i
  | .zero => DiagramColumns.zero M
  | .succ x => DiagramColumns.succ (x.val env)
  | .pair x y => DiagramColumns.pair (x.val env) (y.val env)

def Expr.write (env : Nat → NT B F) : Expr → NT B F
  | .var i => env i
  | .zero => .app (σ := sig) Func.zero .nil
  | .succ x => .app (σ := sig) Func.succ (.cons (x.write env) .nil)
  | .pair x y => DiagramColumns.pairAt (x.write env) (y.write env)

theorem Expr.read (η : Env M B F) (env : Nat → NT B F) (a : Expr) :
    (a.write env).eval η = a.val (fun i => (env i).eval η) := by
  induction a with
  | var | zero => rfl
  | succ x ih => exact congrArg DiagramColumns.succ ih
  | pair x y hx hy => change DiagramColumns.pair _ _ = DiagramColumns.pair _ _; rw [hx,hy]

def Pred.holds (env : Nat → Num M) : Pred → Prop
  | .eq x y => x.val env = y.val env
  | .lt x y => below (x.val env) (y.val env)
  | .beta w i x => Beta (w.val env) (i.val env) (x.val env)
  | .conj p q => p.holds env ∧ q.holds env
  | .disj p q => p.holds env ∨ q.holds env
  | .imp p q => p.holds env → q.holds env
  | .all i p => ∀ x, p.holds (update env i x)
  | .ex i p => ∃ x, p.holds (update env i x)

private def enter (env : Nat → NT B F) (i : Nat) : Nat → NT (N::B) F :=
  update (fun j => (env j).weakenBound N) i (.bvar .here)

def Pred.write (env : Nat → NT B F) : Pred → Formula sig B F
  | .eq x y => .equal (x.write env) (y.write env)
  | .lt x y => DiagramColumns.belowAt (x.write env) (y.write env)
  | .beta w i x => DiagramFormula.entry (w.write env) (i.write env) (x.write env)
  | .conj p q => .conj (p.write env) (q.write env)
  | .disj p q => .disj (p.write env) (q.write env)
  | .imp p q => .imp (p.write env) (q.write env)
  | .all i p => .forallE N (p.write (enter env i))
  | .ex i p => .existsE N (p.write (enter env i))

theorem Pred.numberQuantifiers (p : Pred) (env : Nat → NT B F) : DiagramFormula.numberQuantifiers (p.write env) = true := by
  induction p generalizing B with
  | eq | lt | beta => rfl
  | conj p q hp hq | disj p q hp hq | imp p q hp hq => exact Bool.and_eq_true_iff.mpr ⟨hp _,hq _⟩
  | all _ _ ih | ex _ _ ih => exact ih _

private theorem enter_read (η : Env M B F) (env : Nat → NT B F) (i : Nat) (x : Num M) :
    (fun j => (enter env i j).eval (η.pushBound x)) = update (fun j => (env j).eval η) i x := by
  funext j
  by_cases ji : j=i
  · subst j; simp only [enter,update]; rfl
  · simp only [enter,update,if_neg ji,Term.eval_weakenBound]

theorem Pred.read (p : Pred) (env : Nat → NT B F) (η : Env M B F) :
    (p.write env).satisfies η ↔ p.holds (fun j => (env j).eval η) := by
  induction p generalizing B with
  | eq | lt | beta =>
    simp only [Pred.write,Pred.holds,DiagramColumns.below_read,DiagramFormula.entry_read,Formula.satisfies,Expr.read]
  | conj p q hp hq => exact and_congr (hp env η) (hq env η)
  | disj p q hp hq => exact or_congr (hp env η) (hq env η)
  | imp p q hp hq => exact imp_congr (hp env η) (hq env η)
  | all i p ih => exact forall_congr' fun x => (ih _ _).trans (by rw [enter_read])
  | ex i p ih => exact exists_congr fun x => (ih _ _).trans (by rw [enter_read])

abbrev Test := Nat → Pred
def existsN (p : Expr → Test) : Test := fun i => .ex i (p (.var i) (i+1))
def allN (p : Expr → Test) : Test := fun i => .all i (p (.var i) (i+1))
def and (p q : Test) : Test := fun i => .conj (p i) (q i)
def or (p q : Test) : Test := fun i => .disj (p i) (q i)
def implies (p q : Test) : Test := fun i => .imp (p i) (q i)
def equal (x y : Expr) : Test := fun _ => .eq x y
def less (x y : Expr) : Test := fun _ => .lt x y
def beta (w i x : Expr) : Test := fun _ => .beta w i x
end Language

end Z2BM4.CertificateSyntax
