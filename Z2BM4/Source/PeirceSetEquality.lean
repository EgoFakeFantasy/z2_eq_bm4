import Z2BM4.Source.ComparisonEvidence
import Z2BM4.Source.MinimumConsumer
import Z2BM4.Source.SetTransportTranslation

namespace Item1PeirceSetEquality

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1SchemaChallenge Item1SetTransportTranslation Item1GradedEquality

private abbrev N := Item1StructuralExample.SortName.num

private abbrev tr {B F} (a : Formula sig B F) := translate language a

private theorem arithmetic {B F} (p : Formula sig B F)
    (ok : Item1ComparisonEvidence.Supported (· = N) (fun _ => False) p) : tr p = p := by
  induction p with
  | falsum | truth | rel => rfl
  | equal x y => cases ok; rfl
  | neg a ih => exact congrArg Formula.neg (ih ok)
  | imp a b ih jh | conj a b ih jh | disj a b ih jh | iff a b ih jh =>
    simp only [tr, translate, ih ok.1, jh ok.2]
  | forallE i b ih => exact congrArg (Formula.forallE i) (ih ok.2)
  | existsE i b ih => exact congrArg (Formula.existsE i) (ih ok.2)

private def onlyNumberEquality {B F} : Formula sig B F → Prop
  | .equal (sort := t) _ _ => t = N
  | .imp p q | .conj p q | .disj p q | .iff p q => onlyNumberEquality p ∧ onlyNumberEquality q
  | .forallE _ p | .existsE _ p | .neg p => onlyNumberEquality p
  | _ => True

private theorem translatedEqualities {B F} (a : Formula sig B F) : onlyNumberEquality (tr a) := by
  induction a with
  | equal x y =>
    rename_i sort
    cases sort <;> first | exact rfl | exact ⟨trivial,trivial⟩
  | truth | falsum | rel => trivial
  | imp _ _ p q | conj _ _ p q | disj _ _ p q | iff _ _ p q => exact ⟨p,q⟩
  | forallE _ _ p | existsE _ _ p | neg _ p => exact p

abbrev allowedTheory (a : Sentence sig) := a ≠ Item1NameAssignmentLogic.extensionalitySentence

/-- Translate an arbitrary open Z₂ derivation to one with pointwise set equality.
The generated proof uses neither primitive set substitution nor a theory leaf
for extensionality. -/
noncomputable def prepareTranslated {F} {a : OpenFormula sig F}
    (d : HilbertDerivation Z2 F a) :
    {d' : HilbertDerivation Z2 F (translate language a) // Safe allowedTheory d'} := by
  have allowed (s : Sentence sig) : allowedTheory (tr s) := by
    intro eq
    have good := translatedEqualities s
    rw [eq] at good
    exact Item1StructuralExample.SortName.noConfusion good.2
  have normalized := normalize (allow := allowedTheory) d (fun s _ _ => allowed s)
  exact ⟨Classical.choose normalized, Classical.choose_spec normalized⟩

/-- The normalized minimum principle has the original arithmetic comparison. -/
noncomputable def prepareRestricted (φ : OpenFormula sig [N,N])
    (ok : Item1ComparisonEvidence.Supported (· = N) (fun _ => False) φ)
    (d : HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ)) :
    {d' : HilbertDerivation Z2 [] (Item1MinimumConsumer.sentence φ) // Safe allowedTheory d'} := by
  have same : tr (Item1MinimumConsumer.sentence φ) = Item1MinimumConsumer.sentence φ := by
    unfold Item1MinimumConsumer.sentence Item1CounterexampleSource.minimumSentence
    simp only [tr,translate,translateSub,arithmetic φ ok]
    rfl
  exact same ▸ prepareTranslated d

end Item1PeirceSetEquality
