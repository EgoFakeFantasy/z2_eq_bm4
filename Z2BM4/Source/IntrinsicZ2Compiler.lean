import Z2BM4.Source.IntrinsicSevenInduction
import Z2BM4.Source.IntrinsicSevenLeaves
import Z2BM4.Source.PeirceSetEquality

namespace Item1IntrinsicZ2Compiler

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicSevenCompiler (Producer Leaves)

open Item1IntrinsicArithmeticLeaves (Arithmetic peano)

open Item1PeirceSetEquality (allowedTheory)

variable {F : SortContext sig}

private noncomputable def theory {s : Sentence sig} (ax : Z2 s) (allowed : allowedTheory s) :
    Producer fullModel (Formula.fromSentence (free := F) s) := by
  apply Classical.choice
  cases ax with
  | nonzero => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .nonzero peano.1⟩
  | injective => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .injective peano.2.1⟩
  | predecessor => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .predecessor peano.2.2.1⟩
  | addZero => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .addZero peano.2.2.2.1⟩
  | addSucc => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .addSucc peano.2.2.2.2.1⟩
  | mulZero => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .mulZero peano.2.2.2.2.2.1⟩
  | mulSucc => exact ⟨Item1IntrinsicSevenLeaves.arithmetic .mulSucc peano.2.2.2.2.2.2⟩
  | extensionality => exact False.elim (allowed rfl)
  | induction =>
    exact ⟨⟨20,fun η _ _ wide room {_} k => Item1IntrinsicSevenInduction.source η wide room k⟩⟩
  | comprehension φ => exact ⟨Item1IntrinsicSevenCompiler.comprehension φ⟩

private noncomputable def leaves (locals : List (Item1IntrinsicDescriptor.Tag fullModel)) :
    {G : SortContext sig} → {a : OpenFormula sig G} → (D : HilbertDerivation Z2 G a) →
    Item1SetTransportTranslation.Safe allowedTheory D → Leaves fullModel locals D
  | _,_,.logical_axiom ax,_ => (Item1IntrinsicSevenLeaves.logical ax).openIn _
  | _,_,.theory_axiom ax,ok => (theory ax ok).openIn _
  | _,_,.modus_ponens x f,ok => ⟨leaves locals x ok.1,leaves locals f ok.2⟩
  | _,_,.forall_generalization p,ok | _,_,.free_strengthening p,ok | _,_,.free_substitution _ p,ok =>
    leaves locals p ok

noncomputable def compile {A : OpenFormula sig F} (D : HilbertDerivation Z2 F A)
    (safe : Item1SetTransportTranslation.Safe allowedTheory D) : Producer fullModel A :=
  (Item1IntrinsicSevenCompiler.compile [] D (leaves [] D safe)).closed

/-- On the positive minimum principle for arithmetic comparisons the
normalization leaves the conclusion literally unchanged. -/
noncomputable def minimum {φ : OpenFormula sig [.num,.num]} (arith : Arithmetic φ)
    (D : HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ)) :
    Producer fullModel (Item1MinimumConsumer.sentence φ) :=
  let normalized := Item1PeirceSetEquality.prepareRestricted φ arith D
  compile normalized.val normalized.property

end Item1IntrinsicZ2Compiler
