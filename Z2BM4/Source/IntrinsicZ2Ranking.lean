import Z2BM4.Source.IntrinsicSevenChallenger
import Z2BM4.Source.IntrinsicSourceRanking
import Z2BM4.Source.IntrinsicZ2Compiler

namespace Item1IntrinsicZ2Ranking

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1SchemaChallenge Item1ArithmeticRoot

open Item1IntrinsicSevenChallenger (FormulaR sentence comparisonOfArithmetic link externalP)

open Item1IntrinsicArithmeticLeaves (Arithmetic)

open Item1Reduction.Oracle (seedMatrix)

/-- The cap depends on the source derivation and the syntax of its comparison.
There is no oracle, execution, or source element among its arguments. -/
noncomputable def proofCap {φ : FormulaR} (arith : Arithmetic φ)
    (D : HilbertDerivation Z2 [] (sentence φ)) : Nat :=
  (Item1IntrinsicZ2Compiler.minimum arith D).bound +
    Item1IntrinsicArithmeticLeaves.limit (Item1IntrinsicQuantified.rank φ) +
    Item1IntrinsicQuantified.rank φ + 64

/-- The concrete linked command, with an empty context and permission to
issue requests only to the reserved name for the presented relation. -/
noncomputable def closedCommand {φ : FormulaR} (arith : Arithmetic φ)
    (D : HilbertDerivation Z2 [] (sentence φ)) {R : Nat → Nat → Prop}
    (sound : ∀ y x, R y x → φ.satisfies (Order.endpoints fullModel y x)) :
    Item1IntrinsicSevenChallenger.Out R (proofCap arith D) [] (proofCap arith D+1) :=
  link (comparisonOfArithmetic arith sound) (Item1IntrinsicZ2Compiler.minimum arith D)

/-- Every unannotated proof of the minimum principle for an arithmetic
linear order gives an order embedding below a single proof-dependent seed. -/
theorem embedMinimum (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (φ : FormulaR) (arith : Arithmetic φ) (D : HilbertDerivation Z2 [] (sentence φ))
    {R : Nat → Nat → Prop}
    (sound : ∀ y x, R y x → φ.satisfies (Order.endpoints fullModel y x))
    (total : ∀ x y, x=y ∨ R x y ∨ R y x) :
    ∃ f : Nat → {a : GeneratedArray // GeneratedStrictDescent a (seedMatrix (proofCap arith D+3))},
      (∀ x y, f x=f y → x=y) ∧ ∀ x y, R x y ↔ GeneratedStrictDescent (f x).val (f y).val := by
  let cmd := closedCommand arith D sound
  exact Item1IntrinsicSourceRanking.embedClosed wo
    Item1IntrinsicDescriptorHeap.fullSupply total externalP (proofCap arith D) _ cmd.1 cmd.2

/-- Specialize to the relation defined by the presentation itself. Here
the comparison evidence is constructed without a representation premise. -/
theorem embedPresented (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (φ : FormulaR) (arith : Arithmetic φ) (D : HilbertDerivation Z2 [] (sentence φ))
    (total : ∀ x y : Nat, x=y ∨ φ.satisfies (Order.endpoints fullModel x y) ∨
      φ.satisfies (Order.endpoints fullModel y x)) :
    ∃ f : Nat → {a : GeneratedArray // GeneratedStrictDescent a (seedMatrix (proofCap arith D+3))},
      (∀ x y, f x=f y → x=y) ∧ ∀ x y : Nat,
        φ.satisfies (Order.endpoints fullModel x y) ↔ GeneratedStrictDescent (f x).val (f y).val :=
  embedMinimum wo φ arith D (fun _ _ h => h) total

end Item1IntrinsicZ2Ranking
