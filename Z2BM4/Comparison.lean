import Z2BM4.Upper
import Mathlib.SetTheory.Ordinal.Family
import Mathlib.Computability.RE

/-! Ordinal comparison for recursive linear orders on the natural numbers.
A presentation includes an arithmetic comparison and a Hilbert derivation of
its minimum principle. Well-foundedness follows from that derivation by
soundness in the full model. -/
namespace Z2BM4

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder
open Item1SchemaChallenge Item1ArithmeticRoot
open Item1IntrinsicSevenChallenger (FormulaR sentence)
open Item1IntrinsicArithmeticLeaves (Arithmetic)

def interprets (φ : FormulaR) (x y : Nat) : Prop :=
  φ.satisfies (Order.endpoints fullModel x y)

structure Presentation where
  formula : FormulaR
  arithmetic : Arithmetic formula
  recursive : ComputablePred (fun p : Nat × Nat => interprets formula p.1 p.2)
  transitive : ∀ {x y z}, interprets formula x y → interprets formula y z → interprets formula x z
  comparable : ∀ x y, x = y ∨ interprets formula x y ∨ interprets formula y x
  derivation : HilbertDerivation Z2 [] (sentence formula)

abbrev Presentation.lt (p : Presentation) := interprets p.formula

theorem Presentation.wellFounded (p : Presentation) : WellFounded p.lt := by
  have valid := p.derivation.sound fullModel_models Env.empty
  have minimum := (Item1CounterexampleSource.satisfies_iff_minimal language.toMembership
    p.formula fullModel).mp ((Item1CounterexampleSource.satisfies_iff_minimumSentence
    language.toMembership p.formula fullModel).mpr valid)
  have least : ∀ P : Nat → Prop, (∃ n, P n) → ∃ x, P x ∧ ∀ y, p.lt y x → ¬ P y := minimum
  constructor
  intro n
  apply Classical.byContradiction
  intro bad
  obtain ⟨x,hx,none⟩ := least (fun i => ¬ Acc p.lt i) ⟨n,bad⟩
  apply hx
  exact Acc.intro _ fun y hy => Classical.byContradiction (none y hy)

private theorem isWellOrderOf {α : Type} {r : α → α → Prop} (wf : WellFounded r)
    (total : ∀ x y, x = y ∨ r x y ∨ r y x) : IsWellOrder α r where
  wf := wf
  trichotomous x y noXY noYX := (total x y).resolve_right (fun cases => cases.elim noXY noYX)

instance (p : Presentation) : IsWellOrder Nat p.lt :=
  isWellOrderOf p.wellFounded p.comparable

noncomputable def z2Ordinal : Ordinal.{0} :=
  ⨆ p : Presentation, Ordinal.type p.lt

private theorem matrixWellOrder (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    IsWellOrder GeneratedArray GeneratedStrictDescent :=
  isWellOrderOf wo.wellFounded wo.trichotomy

noncomputable def bm4Type (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) : Ordinal.{0} :=
  letI := matrixWellOrder wo
  Ordinal.type GeneratedStrictDescent

/-- Compile each derivation and take the supremum over its recursive presentation. -/
theorem z2_le_bm4 (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) :
    z2Ordinal ≤ bm4Type wo := by
  letI := matrixWellOrder wo
  apply Ordinal.iSup_le
  intro p
  obtain ⟨f,_,comp⟩ := Item1IntrinsicZ2Ranking.embedPresented wo p.formula
    p.arithmetic p.derivation p.comparable
  apply Ordinal.type_le_iff'.mpr
  exact ⟨RelEmbedding.ofMonotone (fun x => (f x).val) (fun x y xy => (comp x y).mp xy)⟩

/-- The strict initial segment of the BM4 seed of height h. -/
abbrev Matrix.SeedSegment (h : Nat) :=
  {a : GeneratedArray // GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix h)}

/-- Cofinality of Z₂-provable recursive orders among the finite seed segments. -/
def SeedCovered (h : Nat) : Prop :=
  ∃ p : Presentation, ∃ f : Matrix.SeedSegment h → Nat,
    ∀ a b, GeneratedStrictDescent a.val b.val → p.lt (f a) (f b)

/-- Every generated matrix lies below a taller seed. Embedding each seed's strict
segment into a presentation therefore makes the presentations cofinal in BM4. -/
theorem bm4_le_z2_of_seedCovers (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (cover : ∀ h, SeedCovered h) : bm4Type wo ≤ z2Ordinal := by
  letI := matrixWellOrder wo
  apply le_of_not_gt
  intro below
  obtain ⟨a,ha⟩ := Ordinal.typein_surj GeneratedStrictDescent below
  let h := HeightDescent.height_l a.val + 1
  let seed := Item1Reduction.Oracle.seedMatrix h
  have less : GeneratedStrictDescent a seed :=
    Item1Reduction.below_taller_seed wo a h (Nat.lt_succ_self _)
  obtain ⟨p,f,strict⟩ := cover h
  have segment : Ordinal.typein GeneratedStrictDescent seed ≤ Ordinal.type p.lt := by
    rw [← Ordinal.type_subrel]
    apply Ordinal.type_le_iff'.mpr
    exact ⟨RelEmbedding.ofMonotone f strict⟩
  have bound : Ordinal.typein GeneratedStrictDescent seed ≤ z2Ordinal :=
    segment.trans (Ordinal.le_iSup (fun q : Presentation => Ordinal.type q.lt) p)
  exact (not_lt_of_ge bound) (ha ▸ (Ordinal.typein_lt_typein _).mpr less)

end Z2BM4
