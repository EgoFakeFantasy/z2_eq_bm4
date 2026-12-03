import Z2BM4.Source.IntrinsicCode
import Z2BM4.Source.SchemaChallenge

namespace Item1IntrinsicQuantified

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

variable {I : Structure sig} {B F : SortContext sig}

abbrev N := Item1StructuralExample.SortName.num

abbrev S := Item1StructuralExample.SortName.set

abbrev arrowRow (r s : Nat) := max r (s+1)+1

inductive Ty (I : Structure sig) : Nat → Type where
  | bot : Ty I 0
  | mem (n : I.Carrier N) (x : I.Carrier S) : Ty I 0
  | eqv {s : sig.SortSymbol} (a b : I.Carrier s) : Ty I 0
  | kont {r} (a : Ty I r) : Ty I (r+1)
  | proc {r s} (a : Ty I r) (b : Ty I s) : Ty I (arrowRow r s)
  | all (s : sig.SortSymbol) {r} (a : I.Carrier s → Ty I r) : Ty I (r+2)

abbrev Tag (I : Structure sig) := Σ r, Ty I r

abbrev bot : Tag I := ⟨0,.bot⟩

abbrev mem (n : I.Carrier N) (x : I.Carrier S) : Tag I := ⟨0,.mem n x⟩

abbrev eqv {s : sig.SortSymbol} (a b : I.Carrier s) : Tag I := ⟨0,.eqv a b⟩

abbrev kont (a : Tag I) : Tag I := ⟨_,.kont a.2⟩

abbrev proc (a b : Tag I) : Tag I := ⟨_,.proc a.2 b.2⟩

abbrev neg (a : Tag I) := proc a bot

abbrev univ (s : sig.SortSymbol) (r : Nat) (a : I.Carrier s → Ty I r) : Tag I := ⟨_,.all s a⟩

abbrev exist (s : sig.SortSymbol) (r : Nat) (a : I.Carrier s → Ty I r) : Tag I :=
  neg (univ s (arrowRow r 0) (fun x => .proc (a x) .bot))

abbrev pair (a b : Tag I) := neg (proc a (neg b))

abbrev either (a b : Tag I) := proc (neg a) (neg (neg b))

abbrev iffTy (a b : Tag I) := pair (proc a b) (proc b a)

def Param : Tag I → Type
  | ⟨_,.bot⟩ | ⟨_,.kont _⟩ | ⟨_,.proc _ _⟩ => Unit
  | ⟨_,.mem ..⟩ => Empty
  | ⟨_,.eqv a b⟩ => PLift (a ≠ b)
  | ⟨_,.all s _⟩ => I.Carrier s

def args : (t : Tag I) → Param t → List (Tag I)
  | ⟨_,.bot⟩,_ | ⟨_,.eqv ..⟩,_ => []
  | ⟨_,.mem ..⟩, p => nomatch p
  | ⟨_,.kont a⟩,_ => [⟨_,a⟩]
  | ⟨_,.proc a b⟩,_ => [⟨_,a⟩,kont ⟨_,b⟩]
  | ⟨_,.all _ a⟩,p => [kont ⟨_,a p⟩]

/-- The fuel of a saved initializer and of the allocation successor both
fall below the allocating command's grade. Every instruction, including a
future numerical or set specialization, is checked at the common cap V. -/
inductive Code (I : Structure sig) (V : Nat) : List (Tag I) → Nat → Type where
  | call {Γ d t} (fits : t.1 ≤ V) (f : Var Γ t) (p : Param t) (xs : Vars Γ (args t p)) : Code I V Γ d
  | alloc {Γ Δ t d e} (grade : e ≤ d) (fits : t.1 ≤ V) (refs : Vars Γ Δ)
      (body : (p : Param t) → Code I V (args t p ++ Δ) e) (next : Code I V (t::Γ) d) : Code I V Γ (d+1)

def rank {B : SortContext sig} : Formula sig B F → Nat
  | .falsum | .equal .. | .rel .. => 0
  | .truth => arrowRow 0 0
  | .neg a => arrowRow (rank a) 0
  | .imp a b => arrowRow (rank a) (rank b)
  | .conj a b => arrowRow (arrowRow (rank a) (arrowRow (rank b) 0)) 0
  | .disj a b => arrowRow (arrowRow (rank a) 0) (arrowRow (arrowRow (rank b) 0) 0)
  | .iff a b => arrowRow (arrowRow (arrowRow (rank a) (rank b)) (arrowRow (arrowRow (rank b) (rank a)) 0)) 0
  | .forallE _ a => rank a + 2
  | .existsE _ a => arrowRow (arrowRow (rank a) 0 + 2) 0

private def membership : Values I.Carrier [N,S] → Ty I 0
  | .cons n (.cons x .nil) => .mem n x

def readTy {B : SortContext sig} (a : Formula sig B F) (η : Env I B F) : Ty I (rank a) :=
  match a with
  | .falsum => .bot
  | .truth => .proc .bot .bot
  | .rel _ ts => membership (ts.eval η)
  | .equal a b => .eqv (a.eval η) (b.eval η)
  | .neg a => .proc (readTy a η) .bot
  | .imp a b => .proc (readTy a η) (readTy b η)
  | .conj a b => .proc (.proc (readTy a η) (.proc (readTy b η) .bot)) .bot
  | .disj a b => .proc (.proc (readTy a η) .bot) (.proc (.proc (readTy b η) .bot) .bot)
  | .iff a b => .proc (.proc (.proc (readTy a η) (readTy b η)) (.proc (.proc (readTy b η) (readTy a η)) .bot)) .bot
  | .forallE s a => .all s (fun x => readTy a (η.pushBound x))
  | .existsE s a => .proc (.all s (fun x => .proc (readTy a (η.pushBound x)) .bot)) .bot

abbrev read (a : Formula sig B F) (η : Env I B F) : Tag I := ⟨rank a,readTy a η⟩

theorem univ_congr {s : sig.SortSymbol} {r k} {a : I.Carrier s → Ty I r} {b : I.Carrier s → Ty I k}
    (same : ∀ x, (⟨r,a x⟩ : Tag I) = ⟨k,b x⟩) : univ s r a = univ s k b := by
  obtain ⟨x⟩ := I.nonempty s
  obtain rfl : r = k := congrArg Sigma.fst (same x)
  obtain rfl : a = b := funext fun y => eq_of_heq (Sigma.mk.inj (same y)).2
  rfl

theorem exist_congr {s : sig.SortSymbol} {r k} {a : I.Carrier s → Ty I r} {b : I.Carrier s → Ty I k}
    (same : ∀ x, (⟨r,a x⟩ : Tag I) = ⟨k,b x⟩) : exist s r a = exist s k b := by
  apply congrArg neg
  apply univ_congr
  exact fun x => congrArg neg (same x)

private theorem binaryCongr {T U W : Type} (f : T → U → W) {a a' b b'} (x : a = a') (y : b = b') :
    f a b = f a' b' := x ▸ y ▸ rfl

theorem read_substitute {C G : SortContext sig} (a : Formula sig B F) (η : Env I C G)
    (τ : Substitution sig B F C G) : read (a.substitute τ) η = read a (η.pullback τ) := by
  induction a generalizing C G with
  | truth | falsum => cases τ <;> rfl
  | rel r xs =>
    cases τ with
    | id => rfl
    | map u v => exact congrArg (fun vs => (⟨0,membership vs⟩ : Tag I)) (Arguments.eval_substitute η (.map u v) xs)
  | equal x y =>
    cases τ with
    | id => rfl
    | map u v =>
      change eqv _ _ = eqv _ _
      rw [show (x.substituteMapped u v).eval η = _ from Term.eval_substitute η (.map u v) x,
          show (y.substituteMapped u v).eval η = _ from Term.eval_substitute η (.map u v) y]
  | neg a ih => cases τ with
    | id => rfl
    | map u v => exact congrArg neg (ih η (.map u v))
  | imp a b ih jh | conj a b ih jh | disj a b ih jh | iff a b ih jh =>
    cases τ with
    | id => rfl
    | map u v =>
      have left := ih η (.map u v)
      have right := jh η (.map u v)
      first | exact binaryCongr proc left right | exact binaryCongr pair left right
            | exact binaryCongr either left right | exact binaryCongr iffTy left right
  | forallE s a ih | existsE s a ih =>
    cases τ with
    | id => rfl
    | map u v =>
      first | apply univ_congr | apply exist_congr
      intro x
      exact (ih (η.pushBound x) ((Substitution.map u v).liftBound s)).trans (by rw [Env.pullback_liftBound])

theorem read_instantiate {s} (a : Formula sig [s] F) (v : OpenTerm sig F s) (η : Env I [] F) :
    read (a.instantiateTop v) η = read a (η.pushBound (v.eval η)) := by
  simpa only [Formula.instantiateTop,Env.pullback_instantiateTop] using read_substitute a η (Substitution.instantiateTop v)

theorem read_abstractTop {s} (a : OpenFormula sig (s::F)) (η : Env I [] F) (x : I.Carrier s) :
    read a.abstractFreeTop (η.pushBound x) = read a (η.pushFree x) := by
  simpa only [Formula.abstractFreeTop,Env.pullback_abstractFreeTop] using read_substitute a (η.pushBound x) Substitution.abstractFreeTop

theorem read_all {s} (a : OpenFormula sig (s::F)) (η : Env I [] F) :
    read (a.forallFreeTop s) η = univ s (rank a) (fun x => readTy a (η.pushFree x)) :=
  univ_congr (fun x => read_abstractTop a η x)

theorem read_ex {s} (a : OpenFormula sig (s::F)) (η : Env I [] F) :
    read (a.existsFreeTop s) η = exist s (rank a) (fun x => readTy a (η.pushFree x)) :=
  exist_congr (fun x => read_abstractTop a η x)

theorem read_weaken {s} (a : OpenFormula sig F) (η : Env I [] F) (x : I.Carrier s) :
    read (a.weakenFree s) (η.pushFree x) = read a η := by
  let τ : VariableSubstitution sig F [] (s::F) := VariableSubstitution.of_renaming (VariableRenaming.weaken s)
  have rename : a.substituteFree τ = a.weakenFree s := Formula.substituteFree_of_renaming _ _
  rw [← rename]
  exact (read_substitute a (η.pushFree x) (Substitution.free_map τ)).trans (by
    apply congrArg (read a)
    apply Env.ext <;> intros <;> first | rfl | contradiction)

structure Producer (A : OpenFormula sig F) where
  bound : Nat
  emit (I : Structure sig) (η : Env I [] F) (V d : Nat) : bound ≤ V → bound ≤ d →
    {Γ : List (Tag I)} → Var Γ (kont (read A η)) → Code I V Γ d

structure ProducerAt (I : Structure sig) (A : OpenFormula sig F) where
  bound : Nat
  emit (η : Env I [] F) (V d : Nat) : bound ≤ V → bound ≤ d →
    {Γ : List (Tag I)} → Var Γ (kont (read A η)) → Code I V Γ d

def Code.rename {V Γ Δ d} (ren : Vars (T := Tag I) Δ Γ) : Code I V Γ d → Code I V Δ d
  | .call fits f p xs => .call fits (ren.get f) p (ren.bind xs)
  | .alloc grade fits refs body next =>
    .alloc grade fits (ren.bind refs) body (next.rename (.cons .newest ren.weaken))

end Item1IntrinsicQuantified
