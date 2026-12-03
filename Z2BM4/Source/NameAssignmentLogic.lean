import Z2BM4.Source.SchemaChallenge
import Z2BM4.Source.Foundation.Logic.FirstOrder.Derivation.Core

namespace Item1NameAssignmentLogic

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

variable {F B : SortContext sig}

/-- This remaining logical schema transports through an arbitrary formula
using the extensional equality of two differently described sets. -/
def requiresSetTransport {a : OpenFormula sig F} : HilbertBaseAxiom sig a → Prop
  | .equality_substitution i _ _ _ => i = Item1StructuralExample.SortName.set
  | _ => False

abbrev extensionalitySentence := Item1Extensionality.extensionality (F := []) language

end Item1NameAssignmentLogic
