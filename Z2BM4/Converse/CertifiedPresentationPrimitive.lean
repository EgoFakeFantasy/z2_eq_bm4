import Z2BM4.Converse.CertifiedPresentationStandard
import Mathlib.Computability.Primrec.Basic

/-! Standard-model arithmetic graphs for raw BM4 programs.  The primitive
recursion constructor checks a numerical beta history. In a nonstandard
model the certified descent argument only uses its chosen diagram. -/
namespace Z2BM4.CertifiedPresentation.Primitive
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N NT numberQuantifiers)
open StandardCertificateTrace (betaEntry below_iff)
private abbrev bv {B F : SortContext sig} (i : Variable B N) : NT B F := .bvar i
private abbrev wk {B F : SortContext sig} (x : NT B F) := x.weakenBound N
private abbrev w2 (x : NT B F) := wk (wk x)
private abbrev w3 (x : NT B F) := wk (w2 x)
private abbrev inp : NT B [N,N] := .fvar .here
private abbrev out : NT B [N,N] := .fvar (.there .here)
private abbrev z : NT B F := .app (σ := sig) Func.zero .nil
private abbrev s (a : NT B F) := Term.app (σ := sig) Func.succ (.cons a .nil)
private abbrev add (a b : NT B F) := Term.app (σ := sig) Func.add (.cons a (.cons b .nil))
private abbrev mul (a b : NT B F) := Term.app (σ := sig) Func.mul (.cons a (.cons b .nil))

def paired (a b c : NT B F) : Formula sig B F :=
  .disj (.conj (DiagramColumns.belowAt a b) (.equal (add (mul b b) a) c))
    (.conj (.neg (DiagramColumns.belowAt a b)) (.equal (add (add (mul a a) a) b) c))

theorem paired_read (a b c : NT B F) (η : Env fullModel B F) :
    (paired a b c).satisfies η ↔ Nat.pair (a.eval η) (b.eval η) = c.eval η := by
  simp only [paired,Formula.satisfies,DiagramColumns.below_read,below_iff]
  change (a.eval η < b.eval η ∧ b.eval η*b.eval η+a.eval η=c.eval η ∨
    ¬a.eval η < b.eval η ∧ a.eval η*a.eval η+a.eval η+b.eval η=c.eval η) ↔ _
  by_cases h : a.eval η < b.eval η <;> simp [Nat.pair,h,Nat.add_assoc]

def Graph (f : Nat → Nat) (φ : Binary) :=
  numberQuantifiers φ = true ∧ ∀ x y : Nat, Rel (M := fullModel) φ x y ↔ f x = y

private theorem applyGraph (G : Graph f φ) (x y : NT B F) (η : Env fullModel B F) :
    (at₂ φ x y).satisfies η ↔ f (x.eval η) = y.eval η := (at₂_read ..).trans (G.2 _ _)

private theorem pureAt (G : Graph f φ) (x y : NT B F) : numberQuantifiers (at₂ φ x y) = true :=
  (nq_subst _ _).trans G.1

private def step (G : Binary) (v i a b : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <| .conj (paired (w2 i) (w2 a) (bv (.there .here)))
    (.conj (paired (w2 v) (bv (.there .here)) (bv .here)) (at₂ G (bv .here) (w2 b)))

private theorem step_read (G : Graph g φ) (v i a b : NT B F) (η : Env fullModel B F) :
    (step φ v i a b).satisfies η ↔ g (Nat.pair (v.eval η) (Nat.pair (i.eval η) (a.eval η))) = b.eval η := by
  simp only [step,Formula.satisfies,paired_read,applyGraph G,w2,wk,Term.eval_weakenBound]
  change (∃ u t : Nat, Nat.pair _ _ = u ∧ Nat.pair _ u = t ∧ g t = _) ↔ _
  exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩

private def transitions (G : Binary) (v n w : NT B F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk n)) <| .existsE N <| .existsE N <|
    let i := bv (.there (.there .here))
    let a := bv (.there .here)
    let b := bv .here
    .conj (DiagramFormula.entry (w3 w) i a) (.conj (DiagramFormula.entry (w3 w) (s i) b) (step G (w3 v) i a b))

private theorem transitions_read (G : Graph g φ) (v n w : NT B F) (η : Env fullModel B F) :
    (transitions φ v n w).satisfies η ↔ ∀ i : Nat, i<n.eval η →
      (w.eval η).beta (i+1) = g (Nat.pair (v.eval η) (Nat.pair i ((w.eval η).beta i))) := by
  simp only [transitions,Formula.satisfies,DiagramColumns.below_read,below_iff,DiagramFormula.entry_read,betaEntry,
    step_read G,w3,w2,wk,Term.eval_weakenBound]
  change (∀ i : Nat, i<_ → ∃ a b : Nat, (w.eval η).beta i=a ∧ (w.eval η).beta (i+1)=b ∧
    g (Nat.pair _ (Nat.pair i a))=b) ↔ _
  constructor
  · intro h i hi; obtain ⟨_,_,rfl,rfl,e⟩ := h i hi; exact e.symm
  · intro h i hi; exact ⟨_,_,rfl,rfl,(h i hi).symm⟩

private def recFormula (F G : Binary) : Binary :=
  .existsE N <| .existsE N <| .existsE N <| .existsE N <|
    let v := bv (.there (.there (.there .here)))
    let n := bv (.there (.there .here))
    let w := bv (.there .here)
    let a := bv .here
    .conj (paired v n inp) <| .conj (at₂ F v a) <| .conj (DiagramFormula.entry w z a) <|
      .conj (DiagramFormula.entry w n out) (transitions G v n w)

private theorem recursion (F : Graph f φ) (G : Graph g ψ) :
    Graph (Nat.unpaired fun v n => n.rec (f v) fun i a => g (Nat.pair v (Nat.pair i a))) (recFormula φ ψ) := by
  constructor
  · change (true && (numberQuantifiers (at₂ φ _ _) && (true && (true &&
      (true && (true && (true && (true && (true && numberQuantifiers (at₂ ψ _ _)))))))))) = true
    simp only [pureAt F,pureAt G,Bool.true_and]
  · intro x y
    simp only [Rel,recFormula,Formula.satisfies,paired_read,applyGraph F,DiagramFormula.entry_read,betaEntry,transitions_read G]
    change (∃ v n w a : Nat, Nat.pair v n=x ∧ f v=a ∧ w.beta 0=a ∧ w.beta n=y ∧
      ∀ i : Nat, i<n → w.beta (i+1)=g (Nat.pair v (Nat.pair i (w.beta i)))) ↔ _
    let run (v n : Nat) : Nat := n.rec (f v) fun i b => g (Nat.pair v (Nat.pair i b))
    constructor
    · rintro ⟨v,n,w,a,rfl,base,first,last,steps⟩
      have each (i : Nat) (hi : i≤n) : w.beta i = run v i := by
        induction i with
        | zero => exact first.trans base.symm
        | succ i ih => rw [steps i (by omega), ih (by omega)]
      simpa only [Nat.unpaired,Nat.unpair_pair] using (each n le_rfl).symm.trans last
    · intro eq
      let v := x.unpair.1
      let n := x.unpair.2
      let w := StandardCertificateTrace.vector (fun i : Fin (n+1) => run v i)
      have each (i : Nat) (hi : i≤n) : w.beta i = run v i :=
        (betaEntry ..).mp ((StandardCertificateTrace.vectorEntry _ (⟨i,by omega⟩ : Fin (n+1)) _).mpr rfl)
      exact ⟨v,n,w,f v,Nat.pair_unpair _,rfl,each 0 (by omega),(each n le_rfl).trans eq,
        fun i hi => by rw [each _ (by omega),each _ (by omega)]⟩

/-- Every primitive-recursive numerical operation has an arithmetic graph in
the native comparison language. Only its standard extension is asserted. -/
theorem ofPrimrec {f : Nat → Nat} (h : Nat.Primrec f) : ∃ φ : Binary, Graph f φ := by
  induction h with
  | zero => exact ⟨.equal z out,rfl,fun _ _ => Iff.rfl⟩
  | succ => exact ⟨.equal (s inp) out,rfl,fun _ _ => Iff.rfl⟩
  | left =>
    refine ⟨.existsE N (paired out (bv .here) inp),rfl,fun x y => ?_⟩
    simp only [Rel,Formula.satisfies,paired_read]
    change (∃ t : Nat, Nat.pair y t=x) ↔ x.unpair.1=y
    exact ⟨fun ⟨_,e⟩ => e ▸ (Nat.unpair_pair _ _ ▸ rfl),fun e => ⟨x.unpair.2,e ▸ Nat.pair_unpair _⟩⟩
  | right =>
    refine ⟨.existsE N (paired (bv .here) out inp),rfl,fun x y => ?_⟩
    simp only [Rel,Formula.satisfies,paired_read]
    change (∃ t : Nat, Nat.pair t y=x) ↔ x.unpair.2=y
    exact ⟨fun ⟨_,e⟩ => e ▸ (Nat.unpair_pair _ _ ▸ rfl),fun e => ⟨x.unpair.1,e ▸ Nat.pair_unpair _⟩⟩
  | @pair f g hf hg ih jh =>
    obtain ⟨F,ff⟩ := ih
    obtain ⟨G,gg⟩ := jh
    refine ⟨.existsE N (.existsE N <| .conj (at₂ F inp (bv (.there .here)))
      (.conj (at₂ G inp (bv .here)) (paired (bv (.there .here)) (bv .here) out))),?_,fun x y => ?_⟩
    · change (numberQuantifiers (at₂ F _ _) && (numberQuantifiers (at₂ G _ _) && true)) = true
      simp only [pureAt ff,pureAt gg,Bool.true_and]
    · simp only [Rel,Formula.satisfies,applyGraph ff,applyGraph gg,paired_read]
      change (∃ a b : Nat, f x=a ∧ g x=b ∧ Nat.pair a b=y) ↔ _
      exact ⟨fun ⟨_,_,rfl,rfl,h⟩ => h,fun h => ⟨_,_,rfl,rfl,h⟩⟩
  | @comp f g hf hg ih jh =>
    obtain ⟨F,ff⟩ := ih
    obtain ⟨G,gg⟩ := jh
    refine ⟨.existsE N (.conj (at₂ G inp (bv .here)) (at₂ F (bv .here) out)),?_,fun x y => ?_⟩
    · change (numberQuantifiers (at₂ G _ _) && numberQuantifiers (at₂ F _ _)) = true
      simp only [pureAt ff,pureAt gg,Bool.true_and]
    · simp only [Rel,Formula.satisfies,applyGraph gg,applyGraph ff]
      change (∃ a : Nat, g x=a ∧ f a=y) ↔ _
      exact ⟨fun ⟨_,rfl,h⟩ => h,fun h => ⟨_,rfl,h⟩⟩
  | prec hf hg ih jh =>
    obtain ⟨F,ff⟩ := ih
    obtain ⟨G,gg⟩ := jh
    exact ⟨_,recursion ff gg⟩

end Z2BM4.CertifiedPresentation.Primitive
