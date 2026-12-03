import Z2BM4.Converse.DiagramRanking
import Z2BM4.Source.CounterexampleSource

/-! Arithmetic paths and padding for a certificate-guarded one-step relation.
The public endpoints can be the original natural-number matrix codes.  Their
diagram descriptions enter only through a definable graph. -/
namespace Z2BM4.CertifiedPresentation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member below column)
open OrdinalChart (Code IsWellOrder)

abbrev Unary := OpenFormula sig [N]
abbrev Binary := OpenFormula sig [N,N]
universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev bv {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev fv {B F : SortContext sig} (i : Variable F N) : NT B F := .fvar i
private abbrev wk {B F : SortContext sig} (x : NT B F) := x.weakenBound N
private abbrev zero : NT B F := .app (σ := sig) Func.zero .nil
private abbrev succ (x : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons x .nil)

def Holds (p : Unary) (x : Num M) := p.satisfies ((Env.empty (M := M)).pushFree (sort := N) x)
def Rel (r : Binary) (x y : Num M) :=
  r.satisfies (((Env.empty (M := M)).pushFree (sort := N) y).pushFree (sort := N) x)

def at₁ (p : Unary) (x : NT B F) : Formula sig B F := p.substitute
  (show Substitution sig [] [N] B F from .map (fun v => nomatch v) (fun v => match v with | .here => x))
def at₂ (p : Binary) (x y : NT B F) : Formula sig B F := p.substitute
  (show Substitution sig [] [N,N] B F from .map (fun v => nomatch v) (fun v => match v with | .here => x | .there .here => y))

theorem at₁_read (p : Unary) (x : NT B F) (η : Env M B F) :
    (at₁ p x).satisfies η ↔ Holds p (x.eval η) := by
  rw [at₁,Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext <;> intro s v
  · cases v
  · cases v with | here => rfl | there v => cases v

theorem at₂_read (p : Binary) (x y : NT B F) (η : Env M B F) :
    (at₂ p x y).satisfies η ↔ Rel p (x.eval η) (y.eval η) := by
  rw [at₂,Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => p.satisfies e)
  apply Env.ext <;> intro s v
  · cases v
  · cases v with
    | here => rfl
    | there v => cases v with | here => rfl | there v => cases v

theorem nq_subst (p : Formula sig B F) (s : Substitution sig B F B' F') :
    DiagramFormula.numberQuantifiers (p.substitute s) = DiagramFormula.numberQuantifiers p := by
  cases s with
  | id => rfl
  | map b f =>
    change DiagramFormula.numberQuantifiers (Formula.substituteMapped b f p) = _
    induction p generalizing B' F' with
    | truth | falsum | equal | rel => rfl
    | neg _ ih => exact ih _ _
    | imp _ _ l r | conj _ _ l r | disj _ _ l r | iff _ _ l r =>
      exact congr (congrArg Bool.and (l _ _)) (r _ _)
    | forallE s _ ih | existsE s _ ih =>
      cases s with | num => exact ih _ _ | set => rfl

private def stepsAt (edge : Binary) (n w : NT B F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk n)) <| .existsE N <| .existsE N <|
    let i := bv (.there (.there .here))
    let a := bv (.there .here)
    let b := bv .here
    let v := wk (wk (wk w))
    .conj (DiagramFormula.entry v i a) (.conj (DiagramFormula.entry v (succ i) b) (at₂ edge a b))

private theorem steps_read (edge : Binary) (n w : NT B F) (η : Env M B F) :
    (stepsAt edge n w).satisfies η ↔ ∀ i, below i (n.eval η) → ∃ a b,
      DiagramFormula.EntryValue (w.eval η) i a ∧ DiagramFormula.EntryValue (w.eval η) (DiagramColumns.succ i) b ∧ Rel edge a b := by
  simp only [stepsAt,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,at₂_read,wk,Term.eval_weakenBound]
  rfl

def pathAt (edge : Binary) (y x : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <|
    let n := bv (.there .here)
    let w := bv .here
    .conj (.neg (.equal n zero)) <| .conj (DiagramRanking.functionalAt w) <|
    .conj (DiagramFormula.entry w zero (wk (wk y))) <|
    .conj (DiagramFormula.entry w n (wk (wk x))) (stepsAt edge n w)

theorem path_read (edge : Binary) (y x : NT B F) (η : Env M B F) :
    (pathAt edge y x).satisfies η ↔ DiagramRanking.Path (Rel edge) (y.eval η) (x.eval η) := by
  simp only [pathAt,Formula.satisfies,DiagramRanking.functional_read,DiagramFormula.entry_read,
    steps_read,wk,Term.eval_weakenBound]
  rfl

/-- Inactive codes come first in their ordinary numerical order. Active codes
are compared by nonempty paths of checked single steps. -/
def comparison (active : Unary) (step : Binary) : Binary :=
  let y := fv .here
  let x := fv (.there .here)
  let a := at₁ active y
  let b := at₁ active x
  .disj (.conj (.neg a) (.conj (.neg b) (DiagramColumns.belowAt y x)))
    (.disj (.conj (.neg a) b) (.conj a (.conj b (pathAt step y x))))

theorem comparison_read (active : Unary) (step : Binary) (y x : Num M) :
    Rel (comparison active step) y x ↔
      (¬Holds active y ∧ ¬Holds active x ∧ below y x) ∨
      (¬Holds active y ∧ Holds active x) ∨ (Holds active y ∧ Holds active x ∧ DiagramRanking.Path (Rel step) y x) := by
  simp only [Rel,comparison,Formula.satisfies,at₁_read,DiagramColumns.below_read,path_read]
  rfl

theorem comparison_numerical (active : Unary) (step : Binary) (a : DiagramFormula.numberQuantifiers active = true)
    (r : DiagramFormula.numberQuantifiers step = true) :
    DiagramFormula.numberQuantifiers (comparison active step) = true := by
  have pa {B F} (x : NT B F) : DiagramFormula.numberQuantifiers (at₁ active x) = true :=
    (nq_subst _ _).trans a
  have pe {B F} (x y : NT B F) : DiagramFormula.numberQuantifiers (at₂ step x y) = true :=
    (nq_subst _ _).trans r
  have ppath {B F} (x y : NT B F) : DiagramFormula.numberQuantifiers (pathAt step x y) = true := by
    change (true && (true && (true && (true && (true && (true && (true && DiagramFormula.numberQuantifiers (at₂ step _ _)))))))) = true
    rw [pe]
    rfl
  change ((DiagramFormula.numberQuantifiers (at₁ active _) && (DiagramFormula.numberQuantifiers (at₁ active _) && true)) &&
      ((DiagramFormula.numberQuantifiers (at₁ active _) && DiagramFormula.numberQuantifiers (at₁ active _)) &&
      (DiagramFormula.numberQuantifiers (at₁ active _) && (DiagramFormula.numberQuantifiers (at₁ active _) &&
       DiagramFormula.numberQuantifiers (pathAt step _ _))))) = true
  simp only [pa,ppath,Bool.true_and]

/-- A graph of bounds can be pulled back along an internal assignment of
diagrams to public codes. -/
theorem rankPullback (hM : Theory.Models M Z2) (diagrams : Binary) (rank : Real M) :
    ∃ G : Real M, ∀ x b, column G x b ↔ ∃ t, Rel diagrams x t ∧ column rank t b := by
  let p : OpenFormula sig [N,N,S] := .existsE N <| .conj (at₂ diagrams (fv .here) (bv .here))
    (DiagramColumns.columnAt (.fvar (.there (.there .here))) (bv .here) (fv (.there .here)))
  obtain ⟨G,g⟩ := FirstGap.graphOfFormula hM p ((Env.empty (M := M)).pushFree (sort := S) rank)
  refine ⟨G,fun x b => (g x b).trans ?_⟩
  simp only [p,Formula.satisfies,at₂_read,DiagramColumns.column_read]
  rfl

/-- The ranked local steps may use different realizations of a single diagram.
They establish the same literal minimum principle used by the Hilbert compiler. -/
theorem minimum (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) (active : Unary) (step : Binary)
    (W : Code M) (wo : IsWellOrder W) (G : Real M)
    (total : ∀ x, Holds active x → ∃ a, member a W.field ∧ column G x a)
    (drop : DiagramRanking.Decreases W (Rel step) G) :
    (Item1CounterexampleSource.minimumSentence language.toMembership (comparison active step)).TrueIn M := by
  apply (Item1CounterexampleSource.satisfies_iff_minimumSentence _ _ M).mp
  apply (Item1CounterexampleSource.satisfies_iff_minimal _ _ M).mpr
  change ∀ P : Real M, (∃ x, member x P) → ∃ x, member x P ∧ ∀ y, Rel (comparison active step) y x → ¬member y P
  intro P inh
  by_cases bad : ∃ x, member x P ∧ ¬Holds active x
  · let p : OpenFormula sig [N,S] := .conj (.rel () (.cons (fv .here) (.cons (.fvar (.there .here)) .nil)))
      (.neg (at₁ active (fv .here)))
    obtain ⟨Q,q⟩ := DiagramColumns.comprehension_read p (hM _ (.comprehension _)) ((Env.empty (M := M)).pushFree (sort := S) P)
    have xs x : member x Q ↔ member x P ∧ ¬Holds active x := by
      apply (q x).trans
      simp only [p,Formula.satisfies,at₁_read]
      rfl
    obtain ⟨x,xp,least⟩ := FirstGap.leastNumber hM Q (bad.imp fun x h => (xs x).mpr h)
    obtain ⟨xp,inactive⟩ := (xs x).mp xp
    refine ⟨x,xp,fun y smaller yp => ?_⟩
    rcases (comparison_read _ _ y x).mp smaller with ⟨iy,_,lt⟩ | ⟨_,yes⟩ | ⟨_,yes,_⟩
    · exact least _ lt ((xs y).mpr ⟨yp,iy⟩)
    · exact inactive yes
    · exact inactive yes
  · have ok x (xp : member x P) : Holds active x := Classical.byContradiction (fun nx => bad ⟨x,xp,nx⟩)
    obtain ⟨x,xp⟩ := inh
    obtain ⟨a,af,xa⟩ := total x (ok x xp)
    obtain ⟨moves,exactE⟩ := FirstGap.graphOfFormula hM step Env.empty
    have eq : column moves = Rel (M := M) step := funext fun y => funext fun z => propext (exactE y z)
    obtain ⟨p,pp,least⟩ := DiagramRanking.finitePathMinimum hM W wo moves (rank := G) (eq ▸ drop) P ⟨x,a,xp,af,xa⟩
    refine ⟨p,pp,fun y smaller yp => ?_⟩
    rcases (comparison_read _ _ y p).mp smaller with ⟨ny,_⟩ | ⟨ny,_⟩ | ⟨_,_,path⟩
    · exact ny (ok y yp)
    · exact ny (ok y yp)
    · exact least _ (eq ▸ path) yp

end Z2BM4.CertifiedPresentation
