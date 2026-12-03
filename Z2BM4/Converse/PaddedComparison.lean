import Z2BM4.Source.Constructible.PrimitiveCoding
import Z2BM4.Source.Foundation.BMS.HeightDescent

/-! Two primitive recursive witness predicates for the finite-height comparison.
The positive witness lists expansion indices. The negative witness can list
indices in the opposite direction since the generated matrices are linearly ordered. -/
namespace Z2BM4.Comparison

open YesMetaZFC.BMS StabilityFrame ConstructibleBridge

def Active (h n : Nat) : Prop := ArithmeticPresentation.norm_l n = n ∧ HeightDescent.height_l (ArithmeticPresentation.decode_l n).val ≤ h
instance (h n : Nat) : Decidable (Active h n) := inferInstanceAs (Decidable (_ ∧ _))

def Padded (h y x : Nat) : Prop :=
  (¬ Active h y ∧ ¬ Active h x ∧ y < x) ∨ (¬ Active h y ∧ Active h x) ∨
    (Active h y ∧ Active h x ∧ GeneratedStrictDescent (ArithmeticPresentation.decode_l y) (ArithmeticPresentation.decode_l x))

private def indices (w : Nat) := (Encodable.decode (α := List Nat) w).getD []

private def pathTest (y x w : Nat) : Bool :=
  decide ((ArithmeticPresentation.run_l (ArithmeticPresentation.decode_l x).val (indices w)).raw = (ArithmeticPresentation.decode_l y).val.raw ∧
      (ArithmeticPresentation.decode_l x).val.raw ≠ (ArithmeticPresentation.decode_l y).val.raw)

private def positive (h y x w : Nat) : Bool :=
  if Active h y then (if Active h x then pathTest y x w else false)
  else (if Active h x then true else decide (y < x))

private def negative (h y x w : Nat) : Bool := if y = x then true else positive h x y w

private def encodeTest (p : Nat → Nat → Nat → Bool) (z : Nat) : Nat :=
  if p z.unpair.1.unpair.1 z.unpair.1.unpair.2 z.unpair.2 then 1 else 0

def yesTest (h : Nat) := encodeTest (positive h)
def noTest (h : Nat) := encodeTest (negative h)

open Primrec in
private theorem indicesPR : Primrec indices :=
  option_getD.comp Primrec.decode (const [])

open Primrec in
private theorem activePR (h : Nat) : PrimrecPred (Active h) :=
  (Primrec.eq.comp PrimitiveCoding.norm_l Primrec.id).and
    (nat_le.comp (PrimitiveCoding.height_l.comp PrimitiveCoding.decode_l) (const h))

private theorem rawRun (a : ValidArray) (s : List Nat) :
    (ArithmeticPresentation.run_l a s).raw = s.foldl expand a.raw := by
  induction s generalizing a with
  | nil => rfl
  | cons n s ih => exact ih (a.expand n)

open Primrec in
private theorem pathPR : Primrec (fun p : Nat × Nat × Nat => pathTest p.1 p.2.1 p.2.2) := by
  have ran : Primrec (fun p : Nat × Nat × Nat =>
      (ArithmeticPresentation.run_l (ArithmeticPresentation.decode_l p.2.1).val (indices p.2.2)).raw) := by
    exact (list_foldl (indicesPR.comp (snd.comp snd)) (PrimitiveCoding.decode_l.comp (fst.comp snd))
      (PrimitiveCoding.expand_l.comp (fst.comp snd) (snd.comp snd)).to₂).of_eq (fun _ => (rawRun _ _).symm)
  exact ((Primrec.eq.comp ran (PrimitiveCoding.decode_l.comp fst)).and
    (Primrec.eq.comp (PrimitiveCoding.decode_l.comp (fst.comp snd)) (PrimitiveCoding.decode_l.comp fst)).not).decide

open Primrec in
private theorem positivePR (h : Nat) : Primrec (fun p : Nat × Nat × Nat => positive h p.1 p.2.1 p.2.2) :=
  Primrec.ite ((activePR h).comp fst)
    (Primrec.ite ((activePR h).comp (fst.comp snd)) pathPR (const false))
    (Primrec.ite ((activePR h).comp (fst.comp snd)) (const true) (nat_lt.comp fst (fst.comp snd)).decide)

attribute [local irreducible] positive in
open Primrec in
private theorem negativePR (h : Nat) : Primrec (fun p : Nat × Nat × Nat => negative h p.1 p.2.1 p.2.2) := by
  have swapped : Primrec (fun p : Nat × Nat × Nat => (p.2.1, p.1, p.2.2)) :=
    pair (fst.comp snd) (pair fst (snd.comp snd))
  have eq : PrimrecPred (fun p : Nat × Nat × Nat => p.1 = p.2.1) :=
    Primrec.eq.comp fst (fst.comp snd)
  have smaller : Primrec (fun p : Nat × Nat × Nat => positive h p.2.1 p.1 p.2.2) :=
    @Primrec.comp _ _ _ _ _ _ (fun p : Nat × Nat × Nat => positive h p.1 p.2.1 p.2.2) _ (positivePR h) swapped
  change Primrec (fun p : Nat × Nat × Nat => if p.1 = p.2.1 then true else positive h p.2.1 p.1 p.2.2)
  exact Primrec.ite eq (const true) smaller

open Primrec in
private theorem encodePR {p : Nat → Nat → Nat → Bool}
    (hp : Primrec (fun z : Nat × Nat × Nat => p z.1 z.2.1 z.2.2)) : Nat.Primrec (encodeTest p) := by
  have firstPart : Primrec (fun n : Nat => n.unpair.1) := nat_iff.mpr Nat.Primrec.left
  have secondPart : Primrec (fun n : Nat => n.unpair.2) := nat_iff.mpr Nat.Primrec.right
  exact nat_iff.mp ((dom_bool (fun b => if b then 1 else 0)).comp
    (hp.comp (pair (firstPart.comp firstPart) (pair (secondPart.comp firstPart) secondPart))))

theorem yesPR (h : Nat) : Nat.Primrec (yesTest h) := encodePR (positivePR h)
theorem noPR (h : Nat) : Nat.Primrec (noTest h) := encodePR (negativePR h)

private theorem ofRun (a : GeneratedArray) (s : List Nat) :
    let b : GeneratedArray := ⟨ArithmeticPresentation.run_l a.val s,ArithmeticPresentation.generated_run_l a.property s⟩
    b = a ∨ GeneratedStrictDescent b a := by
  induction s generalizing a with
  | nil => exact .inl rfl
  | cons n s ih =>
    let c : GeneratedArray := ⟨a.val.expand n,.expand a.property n⟩
    have e : c = a ∨ GeneratedStrictDescent c a := by
      by_cases same : c.val=a.val
      · exact .inl (Subtype.ext same)
      · exact .inr (.single ⟨⟨n,rfl⟩,same⟩)
    let b : GeneratedArray := ⟨ArithmeticPresentation.run_l c.val s,ArithmeticPresentation.generated_run_l c.property s⟩
    change b = a ∨ GeneratedStrictDescent b a
    rcases ih c with prior | prior
    · rw [show b=c from prior]
      exact e
    · exact .inr (e.elim (fun same => same ▸ prior) (fun edge => prior.trans edge))

private theorem toRun {a b : GeneratedArray} (d : GeneratedStrictDescent a b) :
    ∃ s, ArithmeticPresentation.run_l b.val s = a.val := by
  induction d with
  | single edge =>
    obtain ⟨n,eq⟩ := edge.1
    exact ⟨[n],eq.symm⟩
  | tail prior step ih =>
    obtain ⟨n,eq⟩ := step.1
    obtain ⟨s,hs⟩ := ih
    exact ⟨n :: s,by simpa only [ArithmeticPresentation.run_l,List.foldl_cons,← eq] using hs⟩

private theorem noLoop (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (a : GeneratedArray) : ¬ GeneratedStrictDescent a a := by
  induction a using wo.wellFounded.induction with
  | h a ih => exact fun h => ih a h h

private theorem pathSpec (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (y x : Nat) :
    (∃ w, pathTest y x w = true) ↔ GeneratedStrictDescent (ArithmeticPresentation.decode_l y) (ArithmeticPresentation.decode_l x) := by
  constructor
  · rintro ⟨w,hw⟩
    obtain ⟨same,ne⟩ := of_decide_eq_true hw
    let b : GeneratedArray := ⟨ArithmeticPresentation.run_l (ArithmeticPresentation.decode_l x).val (indices w),ArithmeticPresentation.generated_run_l (ArithmeticPresentation.decode_l x).property _⟩
    have endEq : b=ArithmeticPresentation.decode_l y := Subtype.ext (ValidArray.ext same)
    rcases ofRun (ArithmeticPresentation.decode_l x) (indices w) with eq | d
    · exact False.elim (ne (congrArg (fun t : GeneratedArray => t.val.raw) (eq.symm.trans endEq)))
    · exact endEq ▸ d
  · intro d
    obtain ⟨s,hs⟩ := toRun d
    refine ⟨Encodable.encode s,decide_eq_true ?_⟩
    rw [show indices (Encodable.encode s) = s by simp [indices],hs]
    refine ⟨rfl,fun eq => ?_⟩
    have same : ArithmeticPresentation.decode_l x = ArithmeticPresentation.decode_l y := Subtype.ext (ValidArray.ext eq)
    exact noLoop wo _ (same ▸ d)

private theorem positiveSpec (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h y x : Nat) :
    (∃ w, positive h y x w = true) ↔ Padded h y x := by
  by_cases hy : Active h y <;> by_cases hx : Active h x <;>
    simp [positive,Padded,hy,hx,pathSpec wo]

theorem reverseSpec (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h y x : Nat) :
    (y=x ∨ Padded h x y) ↔ ¬ Padded h y x := by
  by_cases hy : Active h y <;> by_cases hx : Active h x
  · simp only [Padded,hy,hx,not_true_eq_false,false_and,false_or,true_and]
    constructor
    · rintro (rfl|d) e
      · exact noLoop wo _ e
      · exact noLoop wo _ (e.trans d)
    · intro no
      rcases wo.trichotomy (ArithmeticPresentation.decode_l y) (ArithmeticPresentation.decode_l x) with eq | lt | gt
      · exact .inl (hy.1.symm.trans (((ArithmeticPresentation.norm_eq_l _ _).mpr eq).trans hx.1))
      · exact (no lt).elim
      · exact .inr gt
  · have ne : y ≠ x := fun eq => hx (eq ▸ hy)
    simp [Padded,hy,hx,ne]
  · have ne : y ≠ x := fun eq => hy (eq.symm ▸ hx)
    simp [Padded,hy,hx,ne]
  · simp [Padded,hy,hx]; omega

theorem total (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h y x : Nat) :
    y=x ∨ Padded h y x ∨ Padded h x y := by
  by_cases hit : Padded h y x
  · exact .inr (.inl hit)
  · exact ((reverseSpec wo h y x).mpr hit).imp_right Or.inr

theorem transitive (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h : Nat) {a b c : Nat}
    (ab : Padded h a b) (bc : Padded h b c) : Padded h a c := by
  by_cases ha : Active h a <;> by_cases hb : Active h b <;> by_cases hc : Active h c <;>
    simp [Padded,ha,hb,hc] at ab bc ⊢
  · exact wo.transitive ab bc
  · exact Nat.lt_trans ab bc

/-- Coding maps each strict seed segment into the active part of the padded
order at the same height. All codes here are the actual least decode codes. -/
theorem embedSeed (h : Nat) :
    let seed : GeneratedArray := ⟨validSeed h,.seed h⟩
    ∃ f : {a : GeneratedArray // GeneratedStrictDescent a seed} → Nat,
      ∀ a b, GeneratedStrictDescent a.val b.val → Padded h (f a) (f b) := by
  intro seed
  have height : HeightDescent.height_l seed.val = h := by
    simp [seed,HeightDescent.height_l,raw_validSeed,YesMetaZFC.BMS.seed,trimHeight,
      supportHeight_replicate_zero,supportHeight_replicate_one]
  have leHeight {a b : GeneratedArray} (d : GeneratedStrictDescent a b) :
      HeightDescent.height_l a.val ≤ HeightDescent.height_l b.val := by
    induction d with
    | single edge => exact HeightDescent.step_le_l edge
    | tail _ edge ih => exact Nat.le_trans ih (HeightDescent.step_le_l edge)
  have active (a : {a : GeneratedArray // GeneratedStrictDescent a seed}) :
      Active h (ArithmeticPresentation.code_l a.val) := by
    refine ⟨ArithmeticPresentation.norm_code_l _,?_⟩
    rw [ArithmeticPresentation.decode_code_l,← height]
    exact leHeight a.property
  refine ⟨fun a => ArithmeticPresentation.code_l a.val,fun a b ab => Or.inr (Or.inr ⟨active a,active b,?_⟩)⟩
  simpa only [ArithmeticPresentation.decode_code_l] using ab

theorem yesSpec (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h y x : Nat) :
    (∃ w, yesTest h (Nat.pair (Nat.pair y x) w) = 1) ↔ Padded h y x := by
  simpa [yesTest,encodeTest] using positiveSpec wo h y x

theorem noSpec (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (h y x : Nat) :
    (∃ w, noTest h (Nat.pair (Nat.pair y x) w) = 1) ↔ ¬ Padded h y x := by
  rw [← reverseSpec wo h y x,← positiveSpec wo h x y]
  by_cases same : y = x <;> simp [noTest,encodeTest,negative,same]

end Z2BM4.Comparison
