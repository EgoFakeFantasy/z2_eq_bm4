import Z2BM4.Source.CounterexampleSource
import Z2BM4.Source.IntrinsicSevenLeaves

namespace Item1IntrinsicSevenChallenger

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Code Ordinary)

open Item1IntrinsicQuantified (N S Ty mem kont proc neg univ exist pair bot read rank arrowRow)

open Item1IntrinsicSourceTree (Permits SourcedWith)

open Item1ArithmeticRoot

open Item1IntrinsicSevenCompiler (Producer)

abbrev T := Item1IntrinsicQuantified.Tag fullModel

abbrev B (t : T) := Item1IntrinsicDescriptor.Tag.base t

abbrev Tag := Item1IntrinsicDescriptor.Tag fullModel

abbrev FormulaR := OpenFormula sig [N,N]

abbrev sentence (φ : FormulaR) := Item1CounterexampleSource.minimumSentence language.toMembership φ

abbrev P := Item1IntrinsicDescriptorHeap.fullSupply.name 0

abbrev token (Y : fullModel.Carrier S) (n : Nat) : T := mem n Y

abbrev edge (φ : FormulaR) (y x : Nat) := read φ (Order.endpoints fullModel y x)

abbrev edgeFn (φ : FormulaR) (Y : fullModel.Carrier S) (y x : Nat) := proc (edge φ y x) (neg (token Y y))

abbrev minRank (φ : FormulaR) := arrowRow (rank φ) (arrowRow 0 0) + 2

abbrev minimal (φ : FormulaR) (Y : fullModel.Carrier S) (x : Nat) : T :=
  univ N (arrowRow (rank φ) (arrowRow 0 0)) (fun y => (edgeFn φ Y y x).2)

abbrev payload (φ : FormulaR) (Y : fullModel.Carrier S) (x : Nat) := pair (token Y x) (minimal φ Y x)

abbrev payloadRank (φ : FormulaR) := arrowRow (arrowRow 0 (arrowRow (minRank φ) 0)) 0

abbrev witness (φ : FormulaR) (Y : fullModel.Carrier S) : T := exist N (payloadRank φ) (fun x => (payload φ Y x).2)

abbrev inhabited (Y : fullModel.Carrier S) : T := exist N 0 (fun x => (token Y x).2)

abbrev implication (φ : FormulaR) (Y : fullModel.Carrier S) := proc (inhabited Y) (witness φ Y)

abbrev minimum (φ : FormulaR) : T := univ S ((implication φ P).1) (fun Y => (implication φ Y).2)

abbrev handler (φ : FormulaR) (Y : fullModel.Carrier S) : T :=
  univ N (arrowRow (payloadRank φ) 0) (fun x => (neg (payload φ Y x)).2)

abbrev firstHandler (Y : fullModel.Carrier S) : T := univ N (arrowRow 0 0) (fun x => (neg (token Y x)).2)

theorem minimumType (φ : FormulaR) : read (sentence φ) (Env.empty (M := fullModel)) = minimum φ := by
  let relationBody := φ.substitute (Order.underQuantifiers (S := S))
  let scope (Y : fullModel.Carrier S) (x y : Nat) :=
    (((Env.empty (M := fullModel)).pushBound (sort := S) Y).pushBound (sort := N) x).pushBound (sort := N) y
  have interpreted (Y : fullModel.Carrier S) (x y : Nat) :
      Item1IntrinsicQuantified.read relationBody (scope Y x y) = edge φ y x :=
    (Item1IntrinsicQuantified.read_substitute φ _ _).trans (by rw [Order.endpoints_underQuantifiers])
  let prior (Y : fullModel.Carrier S) (x : Nat) := univ N (arrowRow (rank relationBody) (arrowRow 0 0))
    (fun y => (proc (Item1IntrinsicQuantified.read relationBody (scope Y x y)) (neg (token Y y))).2)
  have atCandidate (Y : fullModel.Carrier S) (x : Nat) : prior Y x = minimal φ Y x :=
    Item1IntrinsicQuantified.univ_congr (fun y => congrArg (fun a => proc a (neg (token Y y))) (interpreted Y x y))
  let priorPayload (Y : fullModel.Carrier S) (x : Nat) := pair (token Y x) (prior Y x)
  have atSet (Y : fullModel.Carrier S) :
      exist N ((priorPayload Y 0).1) (fun x => (priorPayload Y x).2) = witness φ Y :=
    Item1IntrinsicQuantified.exist_congr (fun x => congrArg (pair (token Y x)) (atCandidate Y x))
  exact Item1IntrinsicQuantified.univ_congr (fun Y => congrArg (proc (inhabited Y)) (atSet Y))

variable {R : Nat → Nat → Prop} {φ : FormulaR}

abbrev Out (R : Nat → Nat → Prop) (V : Nat) (Γ : List Tag) (d : Nat) :=
  {c : Code fullModel V Γ d // SourcedWith (Permits P R) c}

structure Comparison (φ : FormulaR) (R : Nat → Nat → Prop) where
  bound : Nat
  emit (y x : Nat) : R y x → ∀ {Γ V d}, bound ≤ V → bound ≤ d →
    Var Γ (B (kont (edge φ y x))) → Item1IntrinsicSevenCompiler.Cmd fullModel V Γ d

noncomputable def comparisonOfArithmetic (arith : Item1IntrinsicArithmeticLeaves.Arithmetic φ)
    (represents : ∀ y x, R y x → φ.satisfies (Order.endpoints fullModel y x)) : Comparison φ R where
  bound := Item1IntrinsicArithmeticLeaves.limit (rank φ)
  emit y x legal _ _ _ cap enough k :=
    Item1IntrinsicSevenLeaves.arithmeticPositive φ arith _ (represents y x legal) cap enough k

theorem externalP : Item1IntrinsicTokenOrigin.External Item1IntrinsicDescriptorHeap.fullSupply P :=
  Item1IntrinsicTokenOrigin.externalZero _

private def save {Γ caps V d e} {t : T} (grade : e ≤ d) (cap : t.1 ≤ V) (kind : Ordinary (B t))
    (refs : Vars Γ caps) (body : (p : Item1IntrinsicQuantified.Param t) →
      Out R V (Item1IntrinsicDescriptor.args (B t) p ++ caps) e)
    (after : Out R V (B t::Γ) d) : Out R V Γ (d+1) :=
  ⟨.alloc (t := B t) grade cap kind refs (fun p => (body p).1) after.1,fun p => (body p).2,after.2⟩

private def app {Γ V d} {a b : T} (cap : (proc a b).1 ≤ V)
    (f : Var Γ (B (proc a b))) (x : Var Γ (B a)) (k : Var Γ (B (kont b))) : Out R V Γ d :=
  ⟨.call (t := B (proc a b)) cap f () (.cons x (.cons k .nil)),trivial⟩

private def ret {Γ V d} {a : T} (cap : (kont a).1 ≤ V)
    (k : Var Γ (B (kont a))) (x : Var Γ (B a)) : Out R V Γ d :=
  ⟨.call (t := B (kont a)) cap k () (.cons x .nil),trivial⟩

private def specialize {Γ V d s r} {family : fullModel.Carrier s → Ty fullModel r}
    (cap : r+2 ≤ V) (f : Var Γ (B (univ s r family))) (x : fullModel.Carrier s)
    (k : Var Γ (B (kont ⟨r,family x⟩))) : Out R V Γ d :=
  ⟨.call (t := B (univ s r family)) cap f x (.cons k .nil),trivial⟩

local macro "rows" : tactic =>
  `(tactic| (simp only [minimum,implication,inhabited,witness,handler,firstHandler,payload,payloadRank,
    minimal,minRank,edgeFn,edge,token,exist,neg,pair,proc,univ,mem,kont,bot,Item1IntrinsicQuantified.read,arrowRow] at * <;> omega))

/-- The literal source orders the arguments as comparison evidence followed
by the new membership receipt. The saved number closure is specialized at y. -/
private def comparisonBranch (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V)
    (x y : Nat) (legal : R y x) {Γ : List Tag}
    (py : Var Γ (B (token P y))) (m : Var Γ (B (minimal φ P x))) (k0 : Var Γ (B (kont bot))) :
    Out R V Γ (comp.bound+3) := by
  let E := edge φ y x
  let T := token P y
  let F := edgeFn φ P y x
  apply save (t := kont E) (e := 2) (by omega) (by dsimp only [E]; rows) trivial
    (.cons m (.cons py (.cons k0 .nil)))
  · intro _
    change Out R V [B E,B (minimal φ P x),B T,B (kont bot)] 2
    apply save (t := kont F) (e := 1) (by decide) (by dsimp only [F]; rows) trivial
      (.cons (Var.newest (A := B E)) (.cons (⟨2,rfl⟩ : Var _ (B T)) (.cons ⟨3,rfl⟩ .nil)))
    · intro _
      change Out R V [B F,B E,B T,B (kont bot)] 1
      apply save (t := kont (neg T)) (e := 0) (by decide) (by dsimp only [T]; rows) trivial
        (.cons (⟨2,rfl⟩ : Var _ (B T)) (.cons ⟨3,rfl⟩ .nil))
      · intro _
        exact app (a := T) (b := bot) (by dsimp only [T]; rows) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
      · exact app (a := E) (b := neg T) (by dsimp only [E,T]; rows) ⟨1,rfl⟩ ⟨2,rfl⟩ .newest
    · exact specialize (s := N) (r := arrowRow (rank φ) (arrowRow 0 0)) (family := fun z => (edgeFn φ P z x).2) (by rows) ⟨2,rfl⟩ y .newest
  · let evidence := comp.emit y x legal (V := V) (d := comp.bound+2) (by omega) (by omega) (Var.newest (Γ := Γ) (A := B (kont E)))
    exact ⟨evidence.1,evidence.2.inAny _⟩

/-- Open both fields at the same witness x. The closure that receives its
minimality record has already captured the membership receipt for x. -/
private def caseBody (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V) (x : Nat) :
    Out R V [B (token P x),B (kont (neg (minimal φ P x)))] (comp.bound+5) := by
  apply save (t := neg (minimal φ P x)) (e := comp.bound+4) (Nat.le_refl _) (by rows) trivial
    (.cons (Var.newest (A := B (token P x))) .nil)
  · intro _
    change Out R V [B (minimal φ P x),B (kont bot),B (token P x)] (comp.bound+4)
    let branch (y : Nat) (legal : R y x) :=
      comparisonBranch comp wide x y legal (Γ := B (token P y)::B (minimal φ P x)::B (kont bot)::B (token P x)::[])
        .newest ⟨1,rfl⟩ ⟨2,rfl⟩
    exact ⟨.next R x ⟨2,rfl⟩ (fun y ok => (branch y ok).1),
      ⟨rfl,fun _ h => (Option.some.inj h).symm⟩,fun y ok => (branch y ok).2⟩
  · exact ret (a := neg (minimal φ P x)) (by rows) ⟨2,rfl⟩ .newest

private def pairBody (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V) (x : Nat) :
    Out R V [B (payload φ P x),B (kont bot)] (comp.bound+6) := by
  apply save (t := proc (token P x) (neg (minimal φ P x))) (e := comp.bound+5)
    (Nat.le_refl _) (by rows) trivial .nil
  · intro _; exact caseBody comp wide x
  · exact app (a := proc (token P x) (neg (minimal φ P x))) (b := bot) (by rows) ⟨1,rfl⟩ .newest ⟨2,rfl⟩

private def witnessBody (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V) (x : Nat) :
    Out R V [B (kont (neg (payload φ P x)))] (comp.bound+7) := by
  apply save (t := neg (payload φ P x)) (e := comp.bound+6) (Nat.le_refl _) (by rows) trivial .nil
  · intro _; exact pairBody comp wide x
  · exact ret (a := neg (payload φ P x)) (by rows) ⟨1,rfl⟩ .newest

private def openMinimum (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V) :
    Out R V [B (witness φ P)] (comp.bound+9) := by
  apply save (t := kont bot) (e := 0) (by omega) (by rows) trivial .nil
  · intro _; exact ⟨.call (t := B bot) (Nat.zero_le V) .newest () .nil,trivial⟩
  · apply save (t := handler φ P) (e := comp.bound+7) (Nat.le_refl _) (by rows) trivial .nil
    · intro x; exact witnessBody comp wide x
    · exact app (a := handler φ P) (b := bot) (by rows) ⟨2,rfl⟩ .newest ⟨1,rfl⟩

private def inhabitedBody {V} (wide : 16 ≤ V) (x : Nat) :
    Out R V [B (firstHandler P),B (kont bot),B (token P x)] 1 := by
  apply save (t := kont (neg (token P x))) (e := 0) (by decide) (by rows) trivial
    (.cons (⟨2,rfl⟩ : Var _ (B (token P x))) (.cons (⟨1,rfl⟩ : Var _ (B (kont bot))) .nil))
  · intro _; exact app (a := token P x) (b := bot) (by rows) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
  · exact specialize (s := N) (r := arrowRow 0 0) (family := fun z => (neg (token P z)).2) (by rows) ⟨1,rfl⟩ x .newest

private def provideWitness (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V) :
    Out R V [B (implication φ P)] (comp.bound+12) := by
  let onFirst (x : Nat) : Out R V [B (token P x),B (implication φ P)] (comp.bound+11) := by
    apply save (t := inhabited P) (e := 1) (by omega) (by rows) trivial (.cons Var.newest .nil)
    · intro _; exact inhabitedBody (by omega) x
    · apply save (t := kont (witness φ P)) (e := comp.bound+9) (Nat.le_refl _) (by rows) trivial .nil
      · intro _; exact openMinimum comp wide
      · exact app (a := inhabited P) (b := witness φ P) (by rows) ⟨3,rfl⟩ ⟨1,rfl⟩ .newest
  exact ⟨.first P (fun x => (onFirst x).1),⟨rfl,by simp⟩,fun x => (onFirst x).2⟩

private def consumer (comp : Comparison φ R) {V} (wide : comp.bound + rank φ + 64 ≤ V) :
    Out R V [B (minimum φ)] (comp.bound+13) := by
  apply save (t := kont (implication φ P)) (e := comp.bound+12) (Nat.le_refl _) (by rows) trivial .nil
  · intro _; exact provideWitness comp wide
  · exact specialize (s := S) (r := (implication φ P).1) (family := fun Y => (implication φ Y).2) (by rows) ⟨1,rfl⟩ P .newest

def cap (comp : Comparison φ R) (proof : Producer fullModel (sentence φ)) :=
  proof.bound+comp.bound+rank φ+64

/-- Link a producer for the literal quantified sentence to its formal
consumer. Both the cap and the initial fuel are set before any request. -/
def link (comp : Comparison φ R) (proof : Producer fullModel (sentence φ)) :
    Out R (cap comp proof) [] (cap comp proof+1) := by
  let V := cap comp proof
  have wide : comp.bound + rank φ + 64 ≤ V := by dsimp [V,cap]; omega
  apply save (t := kont (minimum φ)) (e := comp.bound+13) (by omega) (by rows) trivial .nil
  · intro _; exact consumer comp wide
  · let producer := proof.emit Env.empty V V (by dsimp [V,cap]; omega) (by dsimp [V,cap]; omega)
          (Γ := [B (kont (minimum φ))]) (by rw [minimumType]; exact Var.newest)
    exact ⟨producer.1,producer.2.inAny _⟩

end Item1IntrinsicSevenChallenger
