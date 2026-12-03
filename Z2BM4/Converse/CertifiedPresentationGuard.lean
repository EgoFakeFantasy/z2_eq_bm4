import Z2BM4.Converse.CertifiedPresentationStandard
import Z2BM4.Converse.LeastOutput

/-! Matrix codes remain the public domain. A model chooses the least admissible
diagram code for a matrix. Adjacent guarded steps consequently share one
diagram even on a nonstandard path. -/
namespace Z2BM4.CertifiedPresentation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N NT)
open DiagramColumns (Num Real member below column)
open OrdinalChart (Code IsWellOrder)

universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev bv {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev fv {B F : SortContext sig} (i : Variable F N) : NT B F := .fvar i

def canonical (candidate : Binary) : Binary :=
  let x := fv .here
  let d := fv (.there .here)
  .conj (at₂ candidate x d) (.forallE N <| .imp (DiagramColumns.belowAt (bv .here) (d.weakenBound N))
    (.neg (at₂ candidate (x.weakenBound N) (bv .here))))

theorem canonical_read (candidate : Binary) (x d : Num M) :
    Rel (canonical candidate) x d ↔ Rel candidate x d ∧ ∀ c, below c d → ¬Rel candidate x c := by
  simp only [Rel,canonical,Formula.satisfies,at₂_read,DiagramColumns.below_read,Term.eval_weakenBound]
  rfl

theorem canonical_unique (hM : Theory.Models M Z2) (candidate : Binary) {x c d : Num M}
    (hc : Rel (canonical candidate) x c) (hd : Rel (canonical candidate) x d) : c = d := by
  obtain ⟨cc,lc⟩ := (canonical_read _ _ _).mp hc
  obtain ⟨cd,ld⟩ := (canonical_read _ _ _).mp hd
  rcases DiagramPairing.below_trichotomy hM c d with lt | eq | gt
  · exact (ld c lt cc).elim
  · exact eq
  · exact (lc d gt cd).elim

theorem canonical_exists (hM : Theory.Models M Z2) (candidate : Binary) (x : Num M)
    (inh : ∃ d, Rel candidate x d) : ∃ d, Rel (canonical candidate) x d := by
  let p : OpenFormula sig [N,N] := at₂ candidate (fv (.there .here)) (fv .here)
  obtain ⟨P,t⟩ := DiagramColumns.comprehension_read p (hM _ (.comprehension _))
    ((Env.empty (M := M)).pushFree (sort := N) x)
  have val d : member d P ↔ Rel candidate x d := (t d).trans (at₂_read ..)
  obtain ⟨d,dp,least⟩ := FirstGap.leastNumber hM P (inh.imp fun d cd => (val d).mpr cd)
  exact ⟨d,(canonical_read _ _ _).mpr ⟨(val _).mp dp,fun c lt cd => least _ lt ((val _).mpr cd)⟩⟩

def guardedActive (rawGood : Unary) (candidate : Binary) : Unary :=
  .conj rawGood (.existsE N (at₂ (canonical candidate) (fv .here) (bv .here)))

def guardedStep (rawStep candidate check : Binary) : Binary :=
  .conj rawStep <| .existsE N <| .existsE N <|
    let dy := bv (.there .here)
    let dx := bv .here
    .conj (at₂ (canonical candidate) (fv .here) dy) <|
      .conj (at₂ (canonical candidate) (fv (.there .here)) dx) (at₂ check dy dx)

theorem guardedActive_read (good : Unary) (candidate : Binary) (x : Num M) :
    Holds (guardedActive good candidate) x ↔ Holds good x ∧ ∃ d, Rel (canonical candidate) x d := by
  simp only [Holds,guardedActive,Formula.satisfies,at₂_read]
  rfl

theorem guardedStep_read (raw candidate check : Binary) (y x : Num M) :
    Rel (guardedStep raw candidate check) y x ↔ Rel raw y x ∧ ∃ dy dx, Rel (canonical candidate) y dy ∧
      Rel (canonical candidate) x dx ∧ Rel check dy dx := by
  simp only [Rel,guardedStep,Formula.satisfies,at₂_read]
  rfl

theorem guarded_numerical (good : Unary) (raw candidate check : Binary)
    (gp : DiagramFormula.numberQuantifiers good = true) (rp : DiagramFormula.numberQuantifiers raw = true)
    (cp : DiagramFormula.numberQuantifiers candidate = true) (ep : DiagramFormula.numberQuantifiers check = true) :
    DiagramFormula.numberQuantifiers (comparison (guardedActive good candidate) (guardedStep raw candidate check)) = true := by
  have atPure (φ : Binary) (hp : DiagramFormula.numberQuantifiers φ = true) {B F} (y x : NT B F) :
      DiagramFormula.numberQuantifiers (at₂ φ y x) = true := (nq_subst _ _).trans hp
  have can : DiagramFormula.numberQuantifiers (canonical candidate) = true := by
    change (DiagramFormula.numberQuantifiers (at₂ candidate _ _) && (true && DiagramFormula.numberQuantifiers (at₂ candidate _ _))) = true
    simp only [atPure _ cp,Bool.true_and]
  apply comparison_numerical
  · change (DiagramFormula.numberQuantifiers good && DiagramFormula.numberQuantifiers (at₂ (canonical candidate) _ _)) = true
    simp only [gp,atPure _ can,Bool.true_and]
  · change (DiagramFormula.numberQuantifiers raw && (DiagramFormula.numberQuantifiers (at₂ (canonical candidate) _ _) &&
        (DiagramFormula.numberQuantifiers (at₂ (canonical candidate) _ _) && DiagramFormula.numberQuantifiers (at₂ check _ _)))) = true
    simp only [rp,atPure _ can,atPure _ ep,Bool.true_and]

/-- Applying the chart construction to the public comparison needs only local
descent for a pair of diagrams accepted by the certificate checker. -/
theorem guarded_minimum (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2)
    (good : Unary) (raw candidate check : Binary) (W : Code M) (wo : IsWellOrder W) (rank : Real M)
    (initial : ∀ x d, Holds good x → Rel candidate x d → ∃ b, member b W.field ∧ column rank d b)
    (drop : DiagramRanking.Decreases W (Rel check) rank) :
    (Item1CounterexampleSource.minimumSentence language.toMembership
      (comparison (guardedActive good candidate) (guardedStep raw candidate check))).TrueIn M := by
  obtain ⟨G,g⟩ := rankPullback hM (canonical candidate) rank
  apply minimum M hM _ _ W wo G
  · intro x xgood
    obtain ⟨gx,d,dc⟩ := (guardedActive_read _ _ _).mp xgood
    obtain ⟨b,bf,db⟩ := initial x d gx ((canonical_read _ _ _).mp dc).1
    exact ⟨b,bf,(g x b).mpr ⟨d,dc,db⟩⟩
  · intro x b bf xb y step
    obtain ⟨d,dx,db⟩ := (g x b).mp xb
    obtain ⟨_,e,d',dy,dx',edge⟩ := (guardedStep_read _ _ _ _ _).mp step
    obtain rfl := canonical_unique hM _ dx dx'
    obtain ⟨c,cb,ec⟩ := drop d b bf db e edge
    exact ⟨c,cb,(g y c).mpr ⟨e,dy,ec⟩⟩

theorem guarded_standard (good : Unary) (raw candidate check : Binary)
    (total : ∀ x, Holds (M := fullModel) good x → ∃ d, Rel (M := fullModel) candidate x d)
    (cover : ∀ y x, Rel (M := fullModel) raw y x → ∃ dy dx, Rel (M := fullModel) (canonical candidate) y dy ∧
        Rel (M := fullModel) (canonical candidate) x dx ∧ Rel (M := fullModel) check dy dx)
    (y x : Nat) :
    Rel (M := fullModel) (comparison (guardedActive good candidate) (guardedStep raw candidate check)) y x ↔
      (¬Holds (M := fullModel) good y ∧ ¬Holds (M := fullModel) good x ∧ y<x) ∨
      (¬Holds (M := fullModel) good y ∧ Holds (M := fullModel) good x) ∨
      (Holds (M := fullModel) good y ∧ Holds (M := fullModel) good x ∧ Relation.TransGen (Rel (M := fullModel) raw) y x) := by
  have active n : Holds (M := fullModel) (guardedActive good candidate) n ↔ Holds (M := fullModel) good n :=
    (guardedActive_read _ _ _).trans ⟨And.left,fun gn => ⟨gn,canonical_exists fullModel_models _ _ (total n gn)⟩⟩
  have steps : Rel (M := fullModel) (guardedStep raw candidate check) = Rel (M := fullModel) raw :=
    funext fun u => funext fun v => propext ((guardedStep_read _ _ _ _ _).trans ⟨And.left,fun r => ⟨r,cover _ _ r⟩⟩)
  rw [comparison_standard,steps,active,active]

end Z2BM4.CertifiedPresentation
