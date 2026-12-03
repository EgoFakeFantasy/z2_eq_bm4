import Z2BM4.Source.IntrinsicRegular
import Z2BM4.Source.PeirceSource

namespace Item1IntrinsicLogical

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicQuantified

open Item1IntrinsicCode (Var Vars)

variable {I : Structure sig} {F : SortContext sig} {s : sig.SortSymbol}

variable {Γ Δ : List (Tag I)} {V d e : Nat}

/-- The two arguments to an implication body and the single argument to a
continuation are exactly the operands accepted by the machine's call. -/
private def resume (a : Tag I) (room : (kont a).1 ≤ V)
    (k : Var Γ (kont a)) (v : Var Γ a) : Code I V Γ d :=
  .call room k () (.cons v .nil)

private def applyTo (a b : Tag I) (room : (proc a b).1 ≤ V)
    (f : Var Γ (proc a b)) (v : Var Γ a) (k : Var Γ (kont b)) : Code I V Γ d :=
  .call room f () (.cons v (.cons k .nil))

private def saveK (a : Tag I) {d e : Nat} (grade : e ≤ d) (room : (kont a).1 ≤ V)
    (refs : Vars Γ Δ) (body : Code I V (a::Δ) e)
    (next : Code I V (kont a::Γ) d) : Code I V Γ (d+1) :=
  .alloc grade room refs (fun _ => body) next

private def saveF (a b : Tag I) {d e : Nat} (grade : e ≤ d) (room : (proc a b).1 ≤ V)
    (refs : Vars Γ Δ) (body : Code I V (a::kont b::Δ) e)
    (next : Code I V (proc a b::Γ) d) : Code I V Γ (d+1) :=
  .alloc grade room refs (fun _ => body) next

private def object {r : Nat} (a : I.Carrier s → Ty I r) (x : I.Carrier s) : Tag I := ⟨r,a x⟩

private def saveAll {r : Nat} (a : I.Carrier s → Ty I r)
    (grade : e ≤ d) (room : (univ s r a).1 ≤ V) (refs : Vars Γ Δ)
    (body : (x : I.Carrier s) → Code I V (kont (object a x)::Δ) e)
    (next : Code I V (univ s r a::Γ) d) : Code I V Γ (d+1) :=
  .alloc grade room refs body next

private def allAt {r : Nat} (a : I.Carrier s → Ty I r)
    (room : (univ s r a).1 ≤ V) (f : Var Γ (univ s r a)) (x : I.Carrier s)
    (k : Var Γ (kont (object a x))) : Code I V Γ d :=
  .call room f x (.cons k .nil)

/-- Free parameters in every stored body have the same syntactic row bounds
as at the leaf. The allowance also covers the local initializer chain. -/
private def bound (r q : Nat) := r+q+16

local macro "room" : tactic =>
  `(tactic| first | assumption | (simp only [object,univ,kont,proc,neg,exist,bot,arrowRow,bound] at * <;> omega))

private def specialization {r : Nat} (a : I.Carrier s → Ty I r) (x : I.Carrier s)
    (space : bound r 0 ≤ V) (fuel : bound r 0 ≤ d)
    (k : Var Γ (kont (proc (univ s r a) (object a x)))) : Code I V Γ d := by
  cases d with
  | zero => simp [bound] at fuel
  | succ d =>
    apply saveF (univ s r a) (object a x) (e := 0) (by omega) (by room) .nil
    · exact allAt a (by room) .newest x ⟨1,rfl⟩
    · exact resume _ (by room) k.weaken .newest

private def vacuity (s : sig.SortSymbol) (a : Tag I) (space : bound a.1 0 ≤ V) (fuel : bound a.1 0 ≤ d)
    (k : Var Γ (kont (proc a (univ s a.1 (fun _ => a.2))))) : Code I V Γ d := by
  cases d with
  | zero => simp [bound] at fuel
  | succ d =>
    apply saveF a (univ s a.1 (fun _ => a.2)) (e := 1) (by room) (by room) .nil
    · apply saveAll (s := s) (fun _ => a.2) (e := 0) (by omega) (by room) (.cons .newest .nil)
      · intro x
        exact resume a (by room) .newest ⟨1,rfl⟩
      · exact resume _ (by room) ⟨2,rfl⟩ .newest
    · exact resume _ (by room) k.weaken .newest

private def distribution {r q : Nat} (a : I.Carrier s → Ty I r) (b : I.Carrier s → Ty I q)
    (space : bound r q ≤ V) (fuel : bound r q ≤ d)
    (k : Var Γ (kont (proc (univ s (arrowRow r q) (fun z => .proc (a z) (b z)))
      (proc (univ s _ a) (univ s _ b))))) : Code I V Γ d := by
  let f (z : I.Carrier s) : Ty I (arrowRow r q) := .proc (a z) (b z)
  let U := univ (I := I) s _ f
  let A := univ (I := I) s _ a
  let B := univ (I := I) s _ b
  cases d with
  | zero => simp [bound] at fuel
  | succ d =>
    apply saveF U (proc A B) (e := 4) (by room) (by dsimp [U,A,B,f]; room) .nil
    · apply saveF A B (e := 3) (by decide) (by dsimp [A,B]; room) (.cons .newest .nil)
      · apply saveAll b (e := 2) (by decide) (by room)
          (.cons (A := U) ⟨2,rfl⟩ (.cons (A := A) .newest .nil))
        · intro x
          apply saveK (object f x) (e := 1) (by decide) (by dsimp [f]; room)
            (.cons (A := A) ⟨2,rfl⟩ (.cons .newest .nil))
          · apply saveK (object a x) (e := 0) (by decide) (by room)
              (.cons .newest (.cons (A := kont (object b x)) ⟨2,rfl⟩ .nil))
            · exact applyTo _ _ (by room) ⟨1,rfl⟩ .newest ⟨2,rfl⟩
            · exact allAt a (by room) ⟨2,rfl⟩ x .newest
          · exact allAt f (by dsimp [f]; room) ⟨2,rfl⟩ x .newest
        · exact resume B (by dsimp [B]; room) ⟨2,rfl⟩ .newest
      · exact resume (proc A B) (by dsimp [A,B]; room) ⟨2,rfl⟩ .newest
    · exact resume (proc U (proc A B)) (by dsimp [U,A,B,f]; room) k.weaken .newest

private def introduction {r : Nat} (a : I.Carrier s → Ty I r) (x : I.Carrier s)
    (space : bound r 0 ≤ V) (fuel : bound r 0 ≤ d)
    (k : Var Γ (kont (proc (object a x) (exist s r a)))) : Code I V Γ d := by
  let negA (z : I.Carrier s) : Ty I (arrowRow r 0) := .proc (a z) .bot
  let U := univ (I := I) s _ negA
  cases d with
  | zero => simp [bound] at fuel
  | succ d =>
    apply saveF (object a x) (exist s r a) (e := 2) (by room) (by room) .nil
    · apply saveF U bot (e := 1) (by decide) (by dsimp [U,negA]; room) (.cons .newest .nil)
      · apply saveK (neg (object a x)) (e := 0) (by decide) (by room)
          (.cons (A := object a x) ⟨2,rfl⟩ (.cons (A := kont bot) ⟨1,rfl⟩ .nil))
        · exact applyTo (object a x) bot (by room) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
        · exact allAt negA (by dsimp [negA]; room) ⟨1,rfl⟩ x .newest
      · exact resume (exist s r a) (by room) ⟨2,rfl⟩ .newest
    · exact resume _ (by room) k.weaken .newest

/-- The captured caller is used only inside the witness handler. The result
type stays fixed even when the stored existential chooses its witness later. -/
private def elimination {r : Nat} (a : I.Carrier s → Ty I r) (b : Tag I)
    (space : bound r b.1 ≤ V) (fuel : bound r b.1 ≤ d)
    (k : Var Γ (kont (proc (univ s (arrowRow r b.1) (fun z => .proc (a z) b.2))
      (proc (exist s r a) b)))) : Code I V Γ d := by
  let funcs (z : I.Carrier s) : Ty I (arrowRow r b.1) := .proc (a z) b.2
  let negA (z : I.Carrier s) : Ty I (arrowRow r 0) := .proc (a z) .bot
  let H := univ (I := I) s _ funcs
  let U := univ (I := I) s _ negA
  let E := exist s r a
  cases d with
  | zero => simp [bound] at fuel
  | succ d =>
    apply saveF H (proc E b) (e := 4) (by room) (by dsimp [H,E,funcs]; room) .nil
    · apply saveF E b (e := 3) (by decide) (by dsimp [E]; room) (.cons .newest .nil)
      · apply saveAll negA (e := 2) (by decide) (by dsimp [negA]; room)
          (.cons (A := H) ⟨2,rfl⟩ (.cons (A := kont b) ⟨1,rfl⟩ .nil))
        · intro x
          apply saveF (object a x) bot (e := 1) (by decide) (by room)
            (.cons (A := H) ⟨1,rfl⟩ (.cons (A := kont b) ⟨2,rfl⟩ .nil))
          · apply saveK (proc (object a x) b) (e := 0) (by decide) (by room)
              (.cons .newest (.cons (A := kont b) ⟨3,rfl⟩ .nil))
            · exact applyTo _ _ (by room) .newest ⟨1,rfl⟩ ⟨2,rfl⟩
            · exact allAt funcs (by dsimp [funcs]; room) ⟨3,rfl⟩ x .newest
          · exact resume (neg (object a x)) (by room) ⟨1,rfl⟩ .newest
        · apply saveK bot (e := 0) (by decide) (by room) .nil
          · exact .call (t := bot) (by room) .newest () .nil
          · exact applyTo U bot (by dsimp [U,negA]; room) ⟨2,rfl⟩ ⟨1,rfl⟩ .newest
      · exact resume (proc E b) (by dsimp [E]; room) ⟨2,rfl⟩ .newest
    · exact resume (proc H (proc E b)) (by dsimp [H,E,funcs]; room) k.weaken .newest

private def reflexivity (x : I.Carrier s) (space : 1 ≤ V) (fuel : 1 ≤ d)
    (k : Var Γ (kont (eqv x x))) : Code I V Γ d := by
  cases d with
  | zero => omega
  | succ d =>
    apply Code.alloc (t := eqv x x) (e := 0) (by omega) (by exact Nat.zero_le _) .nil
    · intro impossible
      exact (impossible.down rfl).elim
    · exact resume _ space k.weaken .newest

private noncomputable def equalitySub {r : Nat} (a : I.Carrier s → Ty I r) (x y : I.Carrier s)
    (space : bound r 0 ≤ V) (fuel : bound r 0 ≤ d)
    (k : Var Γ (kont (proc (eqv x y) (proc (object a x) (object a y))))) : Code I V Γ d := by
  classical
  cases d with
  | zero => simp [bound] at fuel
  | succ d =>
    apply saveF (eqv x y) (proc (object a x) (object a y)) (e := 1) (by room) (by room) .nil
    · by_cases equal : x = y
      · subst y
        apply saveF (object a x) (object a x) (e := 0) (by decide) (by room) .nil
        · exact resume _ (by room) ⟨1,rfl⟩ .newest
        · exact resume _ (by room) ⟨2,rfl⟩ .newest
      · exact .call (t := eqv x y) (by exact Nat.zero_le _) .newest ⟨equal⟩ .nil
    · exact resume _ (by room) k.weaken .newest

private theorem readImp {B F : SortContext sig} (a b : Formula sig B F) (η : Env I B F) :
    read (a.imp b) η = proc (read a η) (read b η) := rfl

private def specializeLeaf (a : Formula sig [s] F) (v : OpenTerm sig F s) :
    Producer ((Formula.forallE s a).imp (a.instantiateTop v)) where
  bound := bound (rank a) 0
  emit _ η _ _ cap fuel _ k := by
    rw [readImp,read_instantiate] at k
    exact specialization (fun x => readTy a (η.pushBound x)) (v.eval η) cap fuel k

private def vacuousLeaf (s : sig.SortSymbol) (a : OpenFormula sig F) :
    Producer (a.imp ((a.weakenFree s).forallFreeTop s)) where
  bound := bound (rank a) 0
  emit _ η _ _ cap fuel _ k := by
    rw [readImp,read_all] at k
    have same : univ s _ (fun x => readTy (a.weakenFree s) (η.pushFree x)) =
        univ s (rank a) (fun _ => (read a η).2) := univ_congr (fun x => read_weaken a η x)
    rw [same] at k
    exact vacuity s (read a η) cap fuel k

private def distributeLeaf (s : sig.SortSymbol) (a b : OpenFormula sig (s::F)) :
    Producer (((a.imp b).forallFreeTop s).imp ((a.forallFreeTop s).imp (b.forallFreeTop s))) where
  bound := bound (rank a) (rank b)
  emit _ η _ _ cap fuel _ k := by
    simp only [readImp,read_all] at k
    exact distribution (fun x => readTy a (η.pushFree x)) (fun x => readTy b (η.pushFree x)) cap fuel k

private def introLeaf (a : Formula sig [s] F) (v : OpenTerm sig F s) :
    Producer ((a.instantiateTop v).imp (.existsE s a)) where
  bound := bound (rank a) 0
  emit _ η _ _ cap fuel _ k := by
    rw [readImp,read_instantiate] at k
    exact introduction (fun x => readTy a (η.pushBound x)) (v.eval η) cap fuel k

private def elimLeaf (s : sig.SortSymbol) (a : OpenFormula sig (s::F)) (b : OpenFormula sig F) :
    Producer (((a.imp (b.weakenFree s)).forallFreeTop s).imp ((a.existsFreeTop s).imp b)) where
  bound := bound (rank a) (rank b)
  emit _ η _ _ cap fuel _ k := by
    simp only [readImp,read_all,read_ex] at k
    have same : univ s _ (fun x => readTy (a.imp (b.weakenFree s)) (η.pushFree x)) =
        univ s (arrowRow (rank a) (rank b)) (fun x => .proc (readTy a (η.pushFree x)) (readTy b η)) :=
      univ_congr (fun x => congrArg (proc (read a (η.pushFree x))) (read_weaken b η x))
    rw [same] at k
    exact elimination (fun x => readTy a (η.pushFree x)) (read b η) cap fuel k

private def reflLeaf (v : OpenTerm sig F s) : Producer (.equal v v) where
  bound := 1
  emit _ η _ _ cap fuel _ k := reflexivity (v.eval η) cap fuel k

private noncomputable def equalityLeaf (x y : OpenTerm sig F s) (a : Formula sig [s] F) :
    Producer (.imp (.equal x y) (.imp (a.instantiateTop x) (a.instantiateTop y))) where
  bound := bound (rank a) 0
  emit _ η _ _ cap fuel _ k := by
    simp only [readImp,read_instantiate] at k
    exact equalitySub (fun x => readTy a (η.pushBound x)) (x.eval η) (y.eval η) cap fuel k

/-- Inspecting the source leaf alone constructs an executable producer for
all five quantifier and both equality schemata at either sort. -/
noncomputable def logical {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A)
    (other : Item1PeirceSource.propositional ax = false) : Producer A := by
  cases ax <;> try contradiction
  case forall_specialization s a v => exact specializeLeaf a v
  case vacuous_forall s a => exact vacuousLeaf s a
  case forall_distribution s a b => exact distributeLeaf s a b
  case exists_introduction s a v => exact introLeaf a v
  case exists_elimination s a b => exact elimLeaf s a b
  case equality_reflexivity s v => exact reflLeaf v
  case equality_substitution s x y a => exact equalityLeaf x y a

open Item1IntrinsicRegular (Regular)

private theorem regularEqualitySub {r} (a : I.Carrier s → Ty I r) (x y : I.Carrier s)
    (space : bound r 0 ≤ V) (fuel : bound r 0 ≤ d)
    (k : Var Γ (kont (proc (eqv x y) (proc (object a x) (object a y))))) :
    Regular (equalitySub a x y space fuel k) := by
  classical
  obtain ⟨d,rfl⟩ : ∃ e, d=e+1 := ⟨d-1,by unfold bound at fuel; omega⟩
  by_cases eq : x=y
  · subst y
    simp only [equalitySub]
    repeat' first | apply And.intro | intro p | exact True.intro
  · simp only [equalitySub,dif_neg eq]
    repeat' first | apply And.intro | intro p | exact True.intro

/-- Quantifier templates and equality substitution forward their predicate
arguments opaquely, even for a predicate with atomic membership type. -/
theorem regularLogical {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A)
    (other : Item1PeirceSource.propositional ax = false) (η : Env I [] F)
    (V d : Nat) (cap : (logical ax other).bound ≤ V) (fuel : (logical ax other).bound ≤ d)
    {Γ} (k : Var Γ (kont (read A η))) : Regular ((logical ax other).emit I η V d cap fuel k) := by
  cases ax <;> try contradiction
  case equality_substitution => exact regularEqualitySub _ _ _ cap fuel _
  all_goals cases d with
    | zero => exact False.elim (Nat.not_succ_le_zero _ fuel)
    | succ d =>
      repeat' first | apply And.intro | intro p | exact True.intro | exact False.elim (p.down rfl)

end Item1IntrinsicLogical
