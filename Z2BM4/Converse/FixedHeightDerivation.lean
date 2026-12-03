import Z2BM4.Converse.CertifiedPresentationResult
import Z2BM4.NativeCompleteness

namespace Z2BM4.CertifiedPresentation.Raw
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge

/-- Each externally specified height has a Hilbert derivation of the minimum
principle for its arithmetic comparison on the natural numbers. -/
noncomputable def derivation (h : Nat) : HilbertDerivation Z2 []
    (Item1CounterexampleSource.minimumSentence language.toMembership (formula h)) :=
  NativeCompleteness.derive (entails h)

end Z2BM4.CertifiedPresentation.Raw
