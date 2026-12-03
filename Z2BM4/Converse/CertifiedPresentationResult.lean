import Z2BM4.Converse.CertifiedPresentationRaw
import Z2BM4.Converse.CertificateTraceSound
import Z2BM4.Source.IntrinsicArithmeticLeaves

/-! The guarded comparison has its prescribed standard meaning and its minimum
principle holds in every Hilbert model of second-order arithmetic. -/
namespace Z2BM4.CertifiedPresentation.Raw
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open YesMetaZFC.BMS StabilityFrame ConstructibleBridge
open DiagramFormula (N S numberQuantifiers)
open DiagramColumns (Num pair)

private def NumOnly (B : SortContext sig) := ∀ s ∈ B, s = N

private theorem noSetVar {B} (h : NumOnly B) (v : Variable B S) : False := by
  induction B with
  | nil => cases v
  | cons s B ih =>
    cases v with
    | here => cases h _ List.mem_cons_self
    | there v => exact ih (fun k hk => h k (List.mem_cons_of_mem _ hk)) v

private theorem noSetTerm {B F} (hb : NumOnly B) (hf : NumOnly F) (t : Term sig B F S) : False := by
  match t with
  | .bvar v => exact noSetVar hb v
  | .fvar v => exact noSetVar hf v

private theorem numericalArithmetic {B F : SortContext sig} (φ : Formula sig B F)
    (hb : NumOnly B) (hf : NumOnly F) (ok : numberQuantifiers φ = true) :
    Item1IntrinsicArithmeticLeaves.Arithmetic φ := by
  induction φ with
  | truth | falsum => trivial
  | rel r ts =>
    match ts with | .cons _ (.cons X .nil) => exact (noSetTerm hb hf X).elim
  | @equal _ _ s x y => cases s with | num => rfl | set => exact (noSetTerm hb hf x).elim
  | neg _ ih => exact ih hb hf ok
  | imp _ _ il ir | conj _ _ il ir | disj _ _ il ir | iff _ _ il ir =>
    exact ⟨il hb hf (Bool.and_eq_true_iff.mp ok).1,ir hb hf (Bool.and_eq_true_iff.mp ok).2⟩
  | forallE s _ ih | existsE s _ ih =>
    cases s with
    | set => cases ok
    | num =>
      refine ⟨rfl,ih (fun k mem => ?_) hf ok⟩
      rcases List.mem_cons.mp mem with h | h
      · exact h
      · exact hb _ h

theorem arithmetic (h : Nat) : Item1IntrinsicArithmeticLeaves.Arithmetic (formula h) :=
  numericalArithmetic _ (by intro _ h; cases h) (by intro s h; simpa using h) (numerical h)

private theorem pathSpec (t : Tables h) {y x : Nat} (ax : Comparison.Active h x) :
    Relation.TransGen (Rel (M := fullModel) (rawStep t)) y x ↔
      GeneratedStrictDescent (ArithmeticPresentation.decode_l y) (ArithmeticPresentation.decode_l x) := by
  constructor
  · intro d
    clear ax
    induction d with
    | single edge => exact .single ((rawStep_standard t _ _).mp edge).2
    | tail _ edge ih => exact .tail ih ((rawStep_standard t _ _).mp edge).2
  · intro d
    have liftChain {a b : GeneratedArray} (p : GeneratedStrictDescent a b) :
        ∀ i j, ArithmeticPresentation.decode_l i = a → ArithmeticPresentation.decode_l j = b →
          Comparison.Active h j → Relation.TransGen (Rel (M := fullModel) (rawStep t)) i j := by
      induction p with
      | single step =>
        intro i j hi hj bound
        exact .single ((rawStep_standard t i j).mpr ⟨bound,hi.symm ▸ hj.symm ▸ step⟩)
      | @tail a b prior step ih =>
        intro i j hi hj bound
        let k := ArithmeticPresentation.code_l a
        have hk : ArithmeticPresentation.decode_l k = a := ArithmeticPresentation.decode_code_l a
        have edge : GeneratedStep (ArithmeticPresentation.decode_l k) (ArithmeticPresentation.decode_l j) :=
          hk.symm ▸ hj.symm ▸ step
        have active : Comparison.Active h k :=
          ⟨ArithmeticPresentation.norm_code_l a,Nat.le_trans (HeightDescent.step_le_l edge) bound.2⟩
        exact .tail (ih i k hi hk active) ((rawStep_standard t k j).mpr ⟨bound,edge⟩)
    exact liftChain d y x rfl rfl ax

theorem standard (h y x : Nat) : Rel (M := fullModel) (formula h) y x ↔ Comparison.Padded h y x := by
  unfold formula
  rw [guarded_standard _ _ _ _ (fun n _ => hasCandidate _ n) (covers (tables h))]
  simp only [good_standard, Comparison.Padded]
  by_cases ax : Comparison.Active h x
  · rw [pathSpec _ ax]
  · simp [ax]

/-- The finite height selects the reflection construction externally. The model
may have nonstandard widths and nonstandard certificates. -/
theorem entails (h : Nat) (M : Structure.{0,0,0,0} sig) (hM : Theory.Models M Z2) :
    (Item1CounterexampleSource.minimumSentence language.toMembership (formula h)).TrueIn M := by
  obtain ⟨W,o,E,cap,wo,ord,rows,seed⟩ := CertificateRank.initial hM h
  obtain ⟨G,rank⟩ := CertificateRank.rankGraph hM W E (FormalEndpoint.number M h)
  apply guarded_minimum M hM _ _ _ _ W wo G
  · intro x d _ ok
    obtain ⟨w,e,eq,forward⟩ := candidate_forward (tables h) ok
    obtain ⟨f,rep⟩ := seed w e forward
    exact ⟨cap,rep.inField,(rank d cap).mpr ⟨w,e,f,eq,rep⟩⟩
  · intro x a _ xa y step
    obtain ⟨w,e,f,rfl,rep⟩ := (rank x a).mp xa
    obtain ⟨w',e',u,v,rfl,eq,ok⟩ := (checker_read h y _).mp step
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
    obtain ⟨b,g,lt,rep'⟩ := CertificateTraceSound.transfer hM wo ord rows rep ok
    exact ⟨b,lt,(rank _ _).mpr ⟨u,v,g,rfl,rep'⟩⟩

end Z2BM4.CertifiedPresentation.Raw
