import Z2BM4.Converse.DiagramColumns

/-! Arithmetic bounds on the column pairing polynomial inside arbitrary
models of the native Hilbert theory. -/
namespace Z2BM4.DiagramPairing
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num zero succ below pair)
open DiagramFormula (N NT)
universe u
variable {M : Structure.{0,0,0,u} sig} (h : Theory.Models M Z2)

def add (x y : Num M) : Num M := M.funcInterp .add (.cons x (.cons y .nil))
private def mul (x y : Num M) : Num M := M.funcInterp .mul (.cons x (.cons y .nil))
private def le (x y : Num M) := ∃ d, add x d = y

private abbrev O {B} : NT B [N,N,N] := .app (σ := sig) Func.zero .nil
private abbrev X {B} : NT B [N,N,N] := .fvar .here
private abbrev A {B} : NT B [N,N,N] := .fvar (.there .here)
private abbrev Bv {B} : NT B [N,N,N] := .fvar (.there (.there .here))
private abbrev S (x : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons x .nil)
private abbrev addT (x y : NT B F) : NT B F := Term.app (σ := sig) Func.add (.cons x (.cons y .nil))
private abbrev mulT (x y : NT B F) : NT B F := Term.app (σ := sig) Func.mul (.cons x (.cons y .nil))

local infixl:65 " ⊕ " => addT
local infixl:70 " ⊗ " => mulT

include h

private theorem inductionOn (a b : Num M) (p : Num M → Prop) (φ : OpenFormula sig [N,N,N])
    (reads : ∀ x, φ.satisfies ((((Env.empty (M := M)).pushFree b).pushFree a).pushFree x) ↔ p x)
    (base : p (zero M)) (step : ∀ x, p x → p (succ x)) : ∀ x, p x := by
  obtain ⟨P, hp⟩ := DiagramColumns.comprehension_read φ (h _ (.comprehension φ))
    (((Env.empty (M := M)).pushFree b).pushFree a)
  have eq x := (hp x).trans (reads x)
  have ind : ∀ T : DiagramColumns.Real M, (DiagramColumns.member (zero M) T ∧
    (∀ x, DiagramColumns.member x T → DiagramColumns.member (succ x) T)) → ∀ x, DiagramColumns.member x T :=
    h _ .induction
  exact fun x => (eq x).mp (ind P ⟨(eq _).mpr base, fun k hk => (eq _).mpr (step k ((eq _).mp hk))⟩ x)

private theorem az : ∀ a : Num M, add a (zero M) = a := h _ .addZero
private theorem asu : ∀ a b : Num M, add a (succ b) = succ (add a b) := h _ .addSucc
private theorem mz : ∀ a : Num M, mul a (zero M) = zero M := h _ .mulZero
private theorem ms : ∀ a b : Num M, mul a (succ b) = add (mul a b) a := h _ .mulSucc
private theorem inj : ∀ a b : Num M, succ a = succ b → a = b := h _ .injective
private theorem nz : ∀ a : Num M, succ a ≠ zero M := h _ .nonzero
private theorem pred : ∀ a : Num M, a = zero M ∨ ∃ b, a = succ b := h _ .predecessor

private theorem za : ∀ a : Num M, add (zero M) a = a := by
  apply inductionOn h (zero M) (zero M) (fun x => add (zero M) x = x) (.equal (O ⊕ X) X) (fun _ => Iff.rfl)
  · exact az h _
  · intro a ih; rw [asu h, ih]

private theorem sa (a : Num M) : ∀ b, add (succ a) b = succ (add a b) := by
  apply inductionOn h a a (fun x => add (succ a) x = succ (add a x)) (.equal (S A ⊕ X) (S (A ⊕ X))) (fun _ => Iff.rfl)
  · simp only [az h]
  · intro b ih; rw [asu h, asu h, ih]

private theorem assoc (a b : Num M) : ∀ c, add (add a b) c = add a (add b c) := by
  apply inductionOn h a b (fun x => add (add a b) x = add a (add b x)) (.equal ((A ⊕ Bv) ⊕ X) (A ⊕ (Bv ⊕ X))) (fun _ => Iff.rfl)
  · simp only [az h]
  · intro c ih; rw [asu h, asu h, asu h, ih]

private theorem comm (a : Num M) : ∀ b, add a b = add b a := by
  apply inductionOn h a a (fun x => add a x = add x a) (.equal (A ⊕ X) (X ⊕ A)) (fun _ => Iff.rfl)
  · rw [az h, za h]
  · intro b ih; rw [asu h, sa h, ih]

private theorem cancel (b c : Num M) : ∀ a, add a b = add a c → b = c := by
  apply inductionOn h b c (fun x => add x b = add x c → b=c) (.imp (.equal (X ⊕ A) (X ⊕ Bv)) (.equal A Bv)) (fun _ => Iff.rfl)
  · simp only [za h, imp_self]
  · intro a ih eq; rw [sa h, sa h] at eq; exact ih (inj h _ _ eq)

private theorem switch (a b c d : Num M) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  rw [assoc h, ← assoc h b c, comm h b c, assoc h, assoc h]

private theorem madd (a b : Num M) : ∀ c, mul a (add b c) = add (mul a b) (mul a c) := by
  apply inductionOn h a b (fun x => mul a (add b x) = add (mul a b) (mul a x)) (.equal (A ⊗ (Bv ⊕ X)) ((A ⊗ Bv) ⊕ (A ⊗ X))) (fun _ => Iff.rfl)
  · simp only [az h, mz h]
  · intro c ih; rw [asu h, ms h, ms h, ih, assoc h]

private theorem addm (a b : Num M) : ∀ c, mul (add a b) c = add (mul a c) (mul b c) := by
  apply inductionOn h a b (fun x => mul (add a b) x = add (mul a x) (mul b x)) (.equal ((A ⊕ Bv) ⊗ X) ((A ⊗ X) ⊕ (Bv ⊗ X))) (fun _ => Iff.rfl)
  · simp only [mz h, az h]
  · intro c ih; simp only [ms h, ih]; exact switch h _ _ _ _

theorem below_trichotomy (a b : Num M) : below a b ∨ a = b ∨ below b a := by
  let y : NT [N] [N,N,N] := .bvar .here
  let φ : OpenFormula sig [N,N,N] := .forallE N (.disj (DiagramColumns.belowAt X y)
    (.disj (.equal X y) (DiagramColumns.belowAt y X)))
  have reading : ∀ a : Num M, φ.satisfies ((((Env.empty (M := M)).pushFree b).pushFree b).pushFree a) ↔
      ∀ n, below a n ∨ a = n ∨ below n a := by
    intro _
    simp only [φ, Formula.satisfies, DiagramColumns.below_read]
    rfl
  have zs (m : Num M) : below (zero M) (succ m) := ⟨m, za h _⟩
  have ss {m n : Num M} : below m n → below (succ m) (succ n) := by
    rintro ⟨d,eq⟩; exact ⟨d,(sa h _ _).trans (congrArg succ eq)⟩
  apply inductionOn h b b _ φ reading _ _ a b
  · intro n; rcases pred h n with rfl | ⟨n,rfl⟩
    · exact .inr (.inl rfl)
    · exact .inl (zs n)
  · intro m ih n; rcases pred h n with rfl | ⟨n,rfl⟩
    · exact .inr (.inr (zs m))
    · exact (ih n).imp ss (Or.imp (congrArg succ) ss)

theorem below_irrefl (a : Num M) : ¬below a a := by
  rintro ⟨d,eq⟩
  exact nz h _ (cancel h _ _ a (eq.trans (az h a).symm))

private theorem leTrans {a b c : Num M} : le a b → le b c → le a c := by
  rintro ⟨d,rfl⟩ ⟨e,rfl⟩
  exact ⟨add d e,(assoc h _ _ _).symm⟩

private theorem ltLe {a b c : Num M} : below a b → le b c → below a c := by
  rintro ⟨d,rfl⟩ ⟨e,rfl⟩
  refine ⟨add d e,?_⟩
  change add a (succ (add d e)) = add (add a (succ d)) e
  rw [assoc h, sa h]

theorem below_trans {a b c : Num M} (ab : below a b) (bc : below b c) : below a c := by
  obtain ⟨e,eq⟩ := bc
  exact ltLe h ab ⟨succ e,eq⟩

private theorem leLt {a b c : Num M} : le a b → below b c → below a c := by
  rintro ⟨d,rfl⟩ ⟨e,rfl⟩
  refine ⟨add d e,?_⟩
  change add a (succ (add d e)) = add (add a d) (succ e)
  rw [assoc h, asu h d e]

private theorem monoAdd {a b c d : Num M} : le a b → le c d → le (add a c) (add b d) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  exact ⟨add x y,switch h _ _ _ _⟩

private theorem monoMul {a b c d : Num M} : le a b → le c d → le (mul a c) (mul b d) := by
  rintro ⟨x,rfl⟩ ⟨y,rfl⟩
  apply leTrans h (b := mul (add a x) c)
  · exact ⟨mul x c,(addm h _ _ _).symm⟩
  · exact ⟨mul (add a x) y,(madd h _ _ _).symm⟩

private theorem interval {a b c d : Num M} (sm : below (add a b) (add c d)) :
    below (pair a b) (pair c d) := by
  let s := add a b
  let t := add c d
  have atMost : le (succ s) t := by
    rcases sm with ⟨v,hv⟩
    exact ⟨v,(sa h s v).trans ((asu h s v).symm.trans hv)⟩
  have up : le s (succ s) := ⟨succ (zero M),by rw [asu h, az h]⟩
  have self (x : Num M) : le x x := ⟨zero M, az h _⟩
  have lower : le (pair a b) (add (mul (succ s) s) s) :=
    monoAdd h (monoMul h up (self s)) ⟨b,rfl⟩
  have gap : below (add (mul (succ s) s) s) (mul (succ s) (succ s)) := by
    refine ⟨zero M, ?_⟩
    change add (add (mul (succ s) s) s) (succ (zero M)) = _
    rw [asu h, az h, ms h, asu h]
  exact ltLe h (leLt h lower gap) (leTrans h (monoMul h atMost atMost) ⟨c,rfl⟩)

theorem injective {a b c d : Num M} (eq : pair a b = pair c d) : a = c ∧ b = d := by
  rcases below_trichotomy h (add a b) (add c d) with lt | same | gt
  · exact (below_irrefl h _ (eq ▸ interval h lt)).elim
  · change add (mul (add a b) (add a b)) a = add (mul (add c d) (add c d)) c at eq
    rw [same] at eq
    obtain rfl := cancel h a c _ eq
    exact ⟨rfl, cancel h _ _ _ same⟩
  · exact (below_irrefl h _ (eq ▸ interval h gt)).elim

/-- The diagonal address bounds the entire internally n-by-n square. -/
theorem belowDiagonal {i j n : Num M} (hi : below i n) (hj : below j n) :
    below (pair i j) (pair n n) := by
  apply interval h
  rcases hi with ⟨a,ha⟩
  rcases hj with ⟨b,hb⟩
  change add i (succ a) = n at ha
  change add j (succ b) = n at hb
  refine ⟨add a (succ b), ?_⟩
  change add (add i j) (succ (add a (succ b))) = add n n
  rw [← sa h, switch h, ha, hb]

theorem bounded (n : Num M) : ∃ l : Num M, ∀ i j, below i n → below j n → below (pair i j) l :=
  ⟨pair n n, fun _ _ => belowDiagonal h⟩

theorem add_left_injective {w i j : Num M} (eq : add w i = add w j) : i = j :=
  cancel h _ _ _ eq

theorem below_add_left_iff (w i j : Num M) : below (add w i) (add w j) ↔ below i j := by
  constructor
  · rintro ⟨d,e⟩
    exact ⟨d, add_left_injective h ((assoc h _ _ _).symm.trans e)⟩
  · rintro ⟨d,e⟩
    exact ⟨d,(assoc h _ _ _).trans (congrArg (add w) e)⟩

theorem add_assoc (a b c : Num M) : add (add a b) c = add a (add b c) := assoc h a b c

theorem not_add_below (w j : Num M) : ¬ below (add w j) w :=
  fun small => below_irrefl h _ (leLt h ⟨j,rfl⟩ small)

theorem split_add (i w z : Num M) :
    below i (add w z) ↔ below i w ∨ ∃ j, below j z ∧ i = add w j := by
  constructor
  · intro small
    rcases below_trichotomy h i w with iw | eq | wi
    · exact .inl iw
    · obtain rfl := eq
      have reindex := az h i
      exact .inr ⟨zero M,(below_add_left_iff h i _ _).mp (reindex.symm ▸ small),reindex.symm⟩
    · obtain ⟨d,di⟩ := wi
      change add w (succ d) = i at di
      exact .inr ⟨succ d,(below_add_left_iff h w _ _).mp (di.symm ▸ small),di.symm⟩
  · rintro (iw | ⟨j,jz,rfl⟩)
    · exact ltLe h iw ⟨z,rfl⟩
    · exact (below_add_left_iff h _ _ _).mpr jz

end Z2BM4.DiagramPairing
