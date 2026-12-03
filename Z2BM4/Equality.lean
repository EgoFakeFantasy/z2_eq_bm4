import Z2BM4.Comparison
import Z2BM4.Converse.MatrixWellOrder
import Z2BM4.Converse.FixedHeightDerivation
import Z2BM4.Converse.DecidableComparison

/-! Each fixed-height proof yields an arithmetic presentation of a padded order on
all natural numbers. Its active part contains the whole strict segment of the
corresponding BM4 seed. Both inequalities below use the same generated order. -/
namespace Z2BM4

open YesMetaZFC.BMS StabilityFrame

theorem bm4WellOrdered : StrictWellOrder GeneratedArray GeneratedStrictDescent :=
  RowReflection.matrixWellOrder

private theorem readsComparison (h y x : Nat) :
    interprets (CertifiedPresentation.Raw.formula h) y x ↔ Comparison.Padded h y x :=
  CertifiedPresentation.Raw.standard h y x

/-- The natural-number presentation for height h, including its unconditional
object-level Hilbert proof of the minimum principle. -/
noncomputable def fixedHeightPresentation (h : Nat) : Presentation where
  formula := CertifiedPresentation.Raw.formula h
  arithmetic := CertifiedPresentation.Raw.arithmetic h
  recursive := by
    have eq : (fun p : Nat × Nat => interprets (CertifiedPresentation.Raw.formula h) p.1 p.2) =
        (fun p : Nat × Nat => Comparison.Padded h p.1 p.2) :=
      funext fun p => propext (readsComparison h p.1 p.2)
    rw [eq]
    exact Comparison.computablePadded bm4WellOrdered h
  transitive := fun {a b c} ab bc => (readsComparison h a c).2
    (Comparison.transitive bm4WellOrdered h ((readsComparison h a b).1 ab) ((readsComparison h b c).1 bc))
  comparable := fun x y => (Comparison.total bm4WellOrdered h x y).imp_right
    (Or.imp (readsComparison h x y).2 (readsComparison h y x).2)
  derivation := CertifiedPresentation.Raw.derivation h

theorem fixedHeightCovers (h : Nat) : SeedCovered h := by
  obtain ⟨f, mono⟩ := Comparison.embedSeed h
  exact ⟨fixedHeightPresentation h, f, fun a b ab => (readsComparison h (f a) (f b)).2 (mono a b ab)⟩

/-- The order type of the generated Bashicu matrices, ordered by strict descent. -/
noncomputable def bm4Ordinal : Ordinal.{0} := bm4Type bm4WellOrdered

/-- The proof-theoretic ordinal of full second-order arithmetic, using its
recursive arithmetic presentations on ℕ, is the order type of BM4. -/
theorem z2_eq_bm4 : z2Ordinal = bm4Ordinal :=
  le_antisymm (z2_le_bm4 bm4WellOrdered) (bm4_le_z2_of_seedCovers bm4WellOrdered fixedHeightCovers)

end Z2BM4
