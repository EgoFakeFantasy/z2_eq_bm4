import Z2BM4.Source.SchemaChallenge
import Z2BM4.Source.Foundation.Logic.FirstOrder.Completeness.StrongCompleteness
import Z2BM4.Source.Foundation.Automation.SyntaxNatCoding

/-! Henkin completeness for the two-sorted arithmetic signature. A semantic
consequence of Z₂ gives an actual Hilbert derivation in the project’s native syntax. -/
namespace Z2BM4.NativeCompleteness
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open YesMetaZFC.Automation.SyntaxNatCoding

private def symbols : SymbolCoding sig where
  sort := ⟨fun s => match s with | .num => 0 | .set => 1, by intro a b h; cases a <;> cases b <;> simp_all⟩
  function := ⟨fun f => match f with | .zero => 0 | .succ => 1 | .add => 2 | .mul => 3,
    by intro a b h; cases a <;> cases b <;> simp_all⟩
  relation := ⟨fun _ => 0, by intro a b _; cases a; cases b; rfl⟩

noncomputable def derive {s : Sentence sig}
    (entails : ∀ M : Structure.{0,0,0,0} sig, Theory.Models M Z2 → s.TrueIn M) :
    HilbertDerivation Z2 [] s :=
  Classical.choice (Completeness.strong_completeness (schedule symbols) entails)

end Z2BM4.NativeCompleteness
