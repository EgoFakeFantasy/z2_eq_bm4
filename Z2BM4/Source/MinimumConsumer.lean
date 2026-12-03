import Z2BM4.Source.CounterexampleSource
import Z2BM4.Source.SchemaChallenge

namespace Item1MinimumConsumer

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1SchemaChallenge

private abbrev N := Item1StructuralExample.SortName.num

variable (φ : OpenFormula sig [N,N])

abbrev sentence := Item1CounterexampleSource.minimumSentence language.toMembership φ

end Item1MinimumConsumer
