import Z2BM4.Converse.CertifiedPresentationGuard
import Z2BM4.Converse.CertifiedPresentationPrimitive
import Z2BM4.Converse.DecidableComparison
import Z2BM4.Converse.StandardCertificate
import Z2BM4.Converse.CertificateSyntaxChecker
import Z2BM4.Converse.FormalEndpoint

/-! The public comparison uses the original canonical codes for generated BM4
matrices. The graph of primitive-recursive ancestry is used on standard inputs.
The explicit forward-edge guard and the copy checker apply in every model. -/
namespace Z2BM4.CertifiedPresentation.Raw
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open YesMetaZFC.BMS StabilityFrame ConstructibleBridge
open DiagramFormula (N NT numberQuantifiers)
open DiagramColumns (Num below pair)
open StandardCertificateTrace (betaEntry below_iff)
universe u
variable {M : Structure.{0,0,0,u} sig}
private abbrev bv {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev fv {B F : SortContext sig} (i : Variable F N) : NT B F := .fvar i
private abbrev wk {B F : SortContext sig} (x : NT B F) := x.weakenBound N
private abbrev w2 (x : NT B F) := wk (wk x)
private abbrev w3 (x : NT B F) := wk (w2 x)
private abbrev one : NT B F := .app (σ := sig) Func.succ (.cons (.app Func.zero .nil) .nil)

private def numeral {B F : SortContext sig} : Nat → NT B F
  | 0 => .app Func.zero .nil
  | n+1 => .app Func.succ (.cons (numeral n) .nil)

private theorem numeral_read (η : Env M B F) (h : Nat) : (numeral h).eval η = FormalEndpoint.number M h := by
  induction h with | zero => rfl | succ n ih => exact congrArg DiagramColumns.succ ih

private def encodeBool (v : Bool) : Nat := if v then 1 else 0

private theorem liftBool {A : Type} [Primcodable A] {f : A → Bool} (h : Primrec f) :
    Primrec (fun x => encodeBool (f x)) := (Primrec.dom_bool encodeBool).comp h

private theorem liftGraph {f : Nat → Nat} (h : Primrec f) : ∃ φ : Binary, Primitive.Graph f φ := Primitive.ofPrimrec (Primrec.nat_iff.mp h)
private abbrev leftP : Primrec (fun n : Nat => n.unpair.1) := Primrec.nat_iff.mpr Nat.Primrec.left
private abbrev rightP : Primrec (fun n : Nat => n.unpair.2) := Primrec.nat_iff.mpr Nat.Primrec.right

private def width (x : Nat) := (ArithmeticPresentation.decode_l x).val.raw.length
private def edgeValue (code : Nat) := encodeBool <| ArithmeticPresentation.check_l code.unpair.1 code.unpair.2.unpair.1 code.unpair.2.unpair.2
private def ancValue (code : Nat) := encodeBool <| isAncestor (ArithmeticPresentation.decode_l code.unpair.1).val.raw
  code.unpair.2.unpair.1 code.unpair.2.unpair.2.unpair.1 code.unpair.2.unpair.2.unpair.2

private theorem formulas (h : Nat) :
    ∃ good widths edge anc : Binary, Primitive.Graph (fun n => encodeBool (decide (Comparison.Active h n))) good ∧
      Primitive.Graph width widths ∧ Primitive.Graph edgeValue edge ∧ Primitive.Graph ancValue anc := by
  have active : PrimrecPred (Comparison.Active h) := (Primrec.eq.comp PrimitiveCoding.norm_l Primrec.id).and
    (Primrec.nat_le.comp (PrimitiveCoding.height_l.comp PrimitiveCoding.decode_l) (Primrec.const h))
  obtain ⟨good,g⟩ := liftGraph (liftBool active.decide)
  obtain ⟨widths,w⟩ := liftGraph (Primrec.list_length.comp PrimitiveCoding.decode_l)
  obtain ⟨edge,e⟩ := liftGraph (liftBool (PrimitiveCoding.check_l.comp (Primrec.pair leftP
    (Primrec.pair (leftP.comp rightP) (rightP.comp rightP)))))
  obtain ⟨anc,a⟩ := liftGraph (liftBool (PrimitiveCoding.ancestry_l.comp (Primrec.pair (PrimitiveCoding.decode_l.comp leftP)
    (Primrec.pair (leftP.comp rightP) (Primrec.pair ((leftP.comp rightP).comp rightP) ((rightP.comp rightP).comp rightP))))))
  exact ⟨good,widths,edge,anc,g,w,e,a⟩

/-- `tables` is chosen externally at the fixed seed height. -/
structure Tables (h : Nat) where
  active : Binary
  widths : Binary
  steps : Binary
  ancestry : Binary
  active_ok : Primitive.Graph (fun n => encodeBool (decide (Comparison.Active h n))) active
  width_ok : Primitive.Graph width widths
  step_ok : Primitive.Graph edgeValue steps
  ancestry_ok : Primitive.Graph ancValue ancestry

noncomputable def tables (h : Nat) : Tables h := Classical.choice (by
  obtain ⟨g,w,e,a,c₁,c₂,c₃,c₄⟩ := formulas h
  exact ⟨⟨g,w,e,a,c₁,c₂,c₃,c₄⟩⟩)

private def triple (r : Binary) (a b c : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <| .conj (Primitive.paired (w2 b) (w2 c) (bv (.there .here)))
    (.conj (Primitive.paired (w2 a) (bv (.there .here)) (bv .here)) (at₂ r (bv .here) one))

private def quad (r : Binary) (a b c d : NT B F) : Formula sig B F :=
  .existsE N <| .conj (Primitive.paired (wk c) (wk d) (bv .here)) (triple r (wk a) (wk b) (bv .here))

private theorem triple_read (r : Binary) (a b c : NT B F) (η : Env fullModel B F) :
    (triple r a b c).satisfies η ↔ Rel (M := fullModel) r (Nat.pair (a.eval η) (Nat.pair (b.eval η) (c.eval η))) 1 := by
  simp only [triple,Formula.satisfies,Primitive.paired_read,at₂_read,w2,wk,Term.eval_weakenBound]
  change (∃ u v : Nat, Nat.pair _ _=u ∧ Nat.pair _ u=v ∧ Rel (M := fullModel) r v 1) ↔ _
  exact ⟨fun ⟨_,_,rfl,rfl,yes⟩ => yes,fun yes => ⟨_,_,rfl,rfl,yes⟩⟩

private theorem quad_read (r : Binary) (a b c d : NT B F) (η : Env fullModel B F) :
    (quad r a b c d).satisfies η ↔ Rel (M := fullModel) r
      (Nat.pair (a.eval η) (Nat.pair (b.eval η) (Nat.pair (c.eval η) (d.eval η)))) 1 := by
  simp only [quad,Formula.satisfies,Primitive.paired_read,triple_read,wk,Term.eval_weakenBound]
  change (∃ u : Nat, Nat.pair _ _=u ∧ Rel (M := fullModel) r (Nat.pair _ (Nat.pair _ u)) 1) ↔ _
  exact ⟨fun ⟨_,rfl,yes⟩ => yes,fun yes => ⟨_,rfl,yes⟩⟩

def good (t : Tables h) : Unary := at₂ t.active (fv .here) one

def rawStep (t : Tables h) : Binary :=
  .conj (at₁ (good t) (fv (.there .here))) <| .existsE N (triple t.steps (fv .here) (fv (.there .here)) (bv .here))

theorem good_standard (t : Tables h) (x : Nat) : Holds (M := fullModel) (good t) x ↔ Comparison.Active h x := by
  apply (at₂_read ..).trans
  exact (t.active_ok.2 x 1).trans (by simp [encodeBool])

theorem rawStep_standard (t : Tables h) (y x : Nat) : Rel (M := fullModel) (rawStep t) y x ↔
    Comparison.Active h x ∧ GeneratedStep (ArithmeticPresentation.decode_l y) (ArithmeticPresentation.decode_l x) := by
  unfold Rel
  simp only [rawStep,Formula.satisfies,at₁_read,triple_read,good_standard,t.step_ok.2,
    edgeValue,Nat.unpair_pair,encodeBool]
  change (_ ∧ ∃ k, (if ArithmeticPresentation.check_l y x k = true then 1 else 0) = (1:Nat)) ↔ _
  simp only [ite_eq_left_iff,Nat.zero_ne_one,imp_false,not_not]
  exact and_congr Iff.rfl (ArithmeticPresentation.step_iff_l _ _)

private def bitsAt (e k i j : NT B F) := DiagramFormula.entry e (DiagramColumns.pairAt k (DiagramColumns.pairAt i j)) one
private theorem stdNumeral (h : Nat) : FormalEndpoint.number fullModel h = (h : Nat) := by
  induction h with | zero => rfl | succ n ih => exact congrArg Nat.succ ih

private def allPositions (h : Nat) (w : NT B F) (q : Formula sig (N::N::N::B) F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (numeral h)) <| .forallE N <|
    .imp (DiagramColumns.belowAt (bv .here) (w2 w)) <| .forallE N <|
    .imp (DiagramColumns.belowAt (bv .here) (w3 w)) q

private def agrees (t : Tables h) (x w e : NT B F) : Formula sig B F :=
  allPositions h w <|
    let k := bv (.there (.there .here))
    let i := bv (.there .here)
    let j := bv .here
    let bit := bitsAt (w3 e) k i j
    .conj (.imp bit (DiagramColumns.belowAt i j)) (.iff bit (quad t.ancestry (w3 x) k i j))

def candidate (t : Tables h) : Binary :=
  .existsE N <| .existsE N <|
    let w := bv (.there .here)
    let e := bv .here
    .conj (.equal (fv (.there .here)) (DiagramColumns.pairAt w e)) (.conj (at₂ t.widths (fv .here) w) (agrees t (fv .here) w e))

theorem candidate_forward (t : Tables h) {x d : Num M} (yes : Rel (candidate t) x d) :
    ∃ w e, d=pair w e ∧ ∀ k i j, below k (FormalEndpoint.number M h) → below i w → below j w →
      CertificateSyntax.Mark e k i j → below i j := by
  simp only [Rel,candidate,Formula.satisfies,at₂_read,agrees,allPositions,bitsAt,DiagramColumns.below_read,
    DiagramFormula.entry_read,numeral_read,w3,w2,wk,Term.eval_weakenBound] at yes
  obtain ⟨w,e,eq,_,cells⟩ := yes
  exact ⟨w,e,eq,fun k i j hk hi hj => (cells k hk i hi j hj).1⟩

theorem candidate_standard (t : Tables h) (x d : Nat) : Rel (M := fullModel) (candidate t) x d ↔
    ∃ e, d = pair (M := fullModel) (width x) e ∧ ∀ k i j, k<h → i<width x → j<width x →
      (CertificateSyntax.Mark (M := fullModel) e k i j ↔ isAncestor (ArithmeticPresentation.decode_l x).val.raw k i j = true) := by
  unfold Rel
  simp only [candidate,Formula.satisfies,at₂_read,t.width_ok.2,agrees,allPositions,bitsAt,
    DiagramColumns.below_read,below_iff,DiagramFormula.entry_read,numeral_read,
    quad_read,t.ancestry_ok.2,ancValue,Nat.unpair_pair,w3,w2,wk,Term.eval_weakenBound]
  rw [stdNumeral]
  change (∃ w e : Nat, d=pair (M := fullModel) w e ∧ width x=w ∧
    ∀ k<h, ∀ i<w, ∀ j<w, (CertificateSyntax.Mark (M := fullModel) e k i j → i<j) ∧
      (CertificateSyntax.Mark (M := fullModel) e k i j ↔ encodeBool (isAncestor _ k i j)=1)) ↔ _
  have bit (b : Bool) : encodeBool b=1 ↔ b=true := by cases b <;> decide
  constructor
  · rintro ⟨_,e,eq,rfl,cells⟩
    exact ⟨e,eq,fun k i j hk hi hj => ((cells k hk i hi j hj).2).trans (bit _)⟩
  · rintro ⟨e,eq,cells⟩
    refine ⟨_,e,eq,rfl,fun k hk i hi j hj => ?_⟩
    have c := cells k i j hk hi hj
    exact ⟨fun m => isAncestor_lt (c.mp m),c.trans (bit _).symm⟩

theorem hasCandidate (t : Tables h) (x : Nat) : ∃ d, Rel (M := fullModel) (candidate t) x d := by
  let a := (ArithmeticPresentation.decode_l x).val
  let e := StandardCertificateTrace.ancestryMask h a
  exact ⟨_,(candidate_standard t x _).mpr ⟨e,rfl,fun k i j hk hi hj =>
    StandardCertificateTrace.ancestryMask_at h a hk hi hj⟩⟩

def checker (h : Nat) : Binary :=
  .existsE N <| .existsE N <| .existsE N <| .existsE N <|
    let w := bv (.there (.there (.there .here)))
    let e := bv (.there (.there .here))
    let u := bv (.there .here)
    let f := bv .here
    .conj (.equal (fv .here) (DiagramColumns.pairAt u f))
      (.conj (.equal (fv (.there .here)) (DiagramColumns.pairAt w e)) (CertificateSyntax.acceptedAt (numeral h) w e u f))

theorem checker_read (h : Nat) (y x : Num M) : Rel (checker h) y x ↔
    ∃ w e u f, y=pair u f ∧ x=pair w e ∧ CertificateSyntax.Accepted (FormalEndpoint.number M h) w e u f := by
  simp only [Rel,checker,Formula.satisfies,CertificateSyntax.accepted_read,numeral_read]
  rfl

theorem covers (t : Tables h) (y x : Nat) (step : Rel (M := fullModel) (rawStep t) y x) :
    ∃ dy dx, Rel (M := fullModel) (canonical (candidate t)) y dy ∧
      Rel (M := fullModel) (canonical (candidate t)) x dx ∧ Rel (M := fullModel) (checker h) dy dx := by
  obtain ⟨dy,cy⟩ := canonical_exists fullModel_models _ y (hasCandidate t y)
  obtain ⟨dx,cx⟩ := canonical_exists fullModel_models _ x (hasCandidate t x)
  obtain ⟨e,ex,old⟩ := (candidate_standard t x dx).mp ((canonical_read _ x dx).mp cx).1
  obtain ⟨f,fy,new⟩ := (candidate_standard t y dy).mp ((canonical_read _ y dy).mp cy).1
  obtain ⟨good,st⟩ := (rawStep_standard t y x).mp step
  obtain ⟨k,exp⟩ := (ArithmeticPresentation.step_iff_l y x).mpr st
  obtain ⟨eq,changed⟩ := (ArithmeticPresentation.check_iff_l _ _ _).mp exp
  have new' : ∀ k' i j, k'<h → i<((ArithmeticPresentation.decode_l x).val.expand k).raw.length →
      j<((ArithmeticPresentation.decode_l x).val.expand k).raw.length → (CertificateSyntax.Mark (M := fullModel) f k' i j ↔
        isAncestor ((ArithmeticPresentation.decode_l x).val.expand k).raw k' i j = true) := eq ▸ new
  have done := StandardCertificateTrace.expansionAcceptedForMasks h _ good.2 k (fun s => changed (eq.trans s)) old new'
  refine ⟨dy,dx,cy,cx,(checker_read _ _ _).mpr ⟨_,e,_,f,fy,ex,?_⟩⟩
  rw [stdNumeral]
  change CertificateSyntax.Accepted (M := fullModel) h _ e (ArithmeticPresentation.decode_l y).val.raw.length f
  rw [eq]
  exact done

/-- The arithmetic presentation at one fixed external row height. -/
noncomputable def formula (h : Nat) : Binary :=
  comparison (guardedActive (good (tables h)) (candidate (tables h)))
    (guardedStep (rawStep (tables h)) (candidate (tables h)) (checker h))

theorem numerical (h : Nat) : numberQuantifiers (formula h) = true := by
  let t := tables h
  have pureAt (r : Binary) {B F} (a b : NT B F) (hr : numberQuantifiers r=true) :
      numberQuantifiers (at₂ r a b)=true := (nq_subst _ _).trans hr
  have three (r : Binary) {B F} (a b c : NT B F) (hr : numberQuantifiers r=true) :
      numberQuantifiers (triple r a b c)=true := by
    change numberQuantifiers (at₂ r _ _) = true
    exact pureAt _ _ _ hr
  have four (r : Binary) {B F} (a b c d : NT B F) (hr : numberQuantifiers r=true) :
      numberQuantifiers (quad r a b c d)=true := three _ _ _ _ hr
  have g : numberQuantifiers (good t)=true := pureAt _ _ _ t.active_ok.1
  apply guarded_numerical
  · exact g
  · change (numberQuantifiers (at₁ (good t) _) && numberQuantifiers (triple t.steps _ _ _)) = true
    exact Bool.and_eq_true_iff.mpr ⟨(nq_subst _ _).trans g, three _ _ _ _ t.step_ok.1⟩
  · change (numberQuantifiers (at₂ t.widths _ _) && numberQuantifiers (quad t.ancestry _ _ _ _)) = true
    exact Bool.and_eq_true_iff.mpr ⟨pureAt _ _ _ t.width_ok.1, four _ _ _ _ _ t.ancestry_ok.1⟩
  · exact CertificateSyntax.accepted_numberQuantifiers ..

end Z2BM4.CertifiedPresentation.Raw
