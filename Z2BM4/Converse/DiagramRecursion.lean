import Z2BM4.Converse.OrdinalChart
import Z2BM4.Converse.GraphRow

/-! Transfinite recursion on the numerical keys of a coded relation in an
arbitrary model of Z₂. The defining formula tests one bit of a history.
The relation need only be transitive and internally well-founded. Keys
at the same stage may be incomparable. -/
namespace Z2BM4.DiagramRecursion

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member)
open OrdinalChart (Code Minimum ltAt lt_read)

universe u
variable {M : Structure.{0,0,0,u} sig}

def Partial (A : Code M) (rule : Num M → Real M → Prop) (t : Num M) (H : Real M) : Prop :=
  ∀ x, x = t ∨ A.lt x t → (member x H ↔ rule x H)

def Local (A : Code M) (rule : Num M → Real M → Prop) : Prop :=
  ∀ t, member t A.field → ∀ H K, (∀ x, A.lt x t → (member x H ↔ member x K)) →
    (rule t H ↔ rule t K)

private abbrev memAt (x : NT B F) (P : DiagramFormula.ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))

private def disagreements : OpenFormula sig [N,N,S,S,S,S] :=
  let x : NT [] [N,N,S,S,S,S] := .fvar .here
  let t : NT [] [N,N,S,S,S,S] := .fvar (.there .here)
  let f : DiagramFormula.ST [] [N,N,S,S,S,S] := .fvar (.there (.there .here))
  let o : DiagramFormula.ST [] [N,N,S,S,S,S] := .fvar (.there (.there (.there .here)))
  let H : DiagramFormula.ST [] [N,N,S,S,S,S] := .fvar (.there (.there (.there (.there .here))))
  let K : DiagramFormula.ST [] [N,N,S,S,S,S] := .fvar (.there (.there (.there (.there (.there .here)))))
  .conj (.disj (.equal x t) (ltAt f o x t)) (.neg (.iff (memAt x H) (memAt x K)))

private theorem restrictPartial {A : Code M} {rule : Num M → Real M → Prop}
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z) {s t : Num M} {H : Real M}
    (p : Partial A rule t H) (st : A.lt s t) : Partial A rule s H := by
  intro x hx
  rcases hx with rfl | xs
  · exact p x (.inr st)
  · exact p x (.inr (transA xs st))

/-- The two partial solutions can be arbitrary reals. A least disagreement
in their common segment contradicts locality of the defining operation. -/
theorem agreement (hM : Theory.Models M Z2) {A : Code M} (minA : Minimum A)
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z)
    {rule : Num M → Real M → Prop} (same : Local A rule)
    {t : Num M} (inField : member t A.field) {H K : Real M}
    (h : Partial A rule t H) (k : Partial A rule t K) :
    ∀ x, x = t ∨ A.lt x t → (member x H ↔ member x K) := by
  let η := (((((Env.empty (M := M)).pushFree (sort := S) K).pushFree (sort := S) H).pushFree
    (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := N) t
  obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read disagreements (hM _ (.comprehension disagreements)) η
  change ∀ x, member x D ↔ (x = t ∨ A.lt x t) ∧ ¬(member x H ↔ member x K) at hD
  intro x hx
  apply Classical.byContradiction
  intro diff
  have xf : member x A.field := hx.elim (fun e => e ▸ inField) (fun l => l.1)
  obtain ⟨p,pf,pD,least⟩ := minA D ⟨x,xf,(hD x).mpr ⟨hx,diff⟩⟩
  obtain ⟨pt,notSame⟩ := (hD p).mp pD
  have below (z : Num M) (zp : A.lt z p) : member z H ↔ member z K := by
    apply Classical.byContradiction
    intro no
    have zt := pt.elim (fun e => e ▸ zp) (fun v => transA zp v)
    exact least z zp ((hD z).mpr ⟨.inr zt,no⟩)
  exact notSame ((h p pt).trans ((same p pf H K below).trans (k p pt).symm))

private abbrev Params (B G F : SortContext sig) := ∀ {s}, Variable F s → Term sig B G s

private def ruleAt (φ : OpenFormula sig (N::S::F)) (ρ : Params B G F)
    (x : NT B G) (H : DiagramFormula.ST B G) : Formula sig B G :=
  let σ : Substitution sig [] (N::S::F) B G := .map (fun v => nomatch v) (fun v => match v with
    | .here => x | .there .here => H | .there (.there j) => ρ j)
  φ.substitute σ

def evalRule (φ : OpenFormula sig (N::S::F)) (η : Env M [] F) (x : Num M) (H : Real M) : Prop :=
  φ.satisfies ((η.pushFree (sort := S) H).pushFree (sort := N) x)

private theorem ruleAt_read (φ : OpenFormula sig (N::S::F)) (η : Env M [] F)
    (ξ : Env M B G) (ρ : Params B G F)
    (correct : ∀ {s} (v : Variable F s), (ρ v).eval ξ = η.freeVal v)
    (x : NT B G) (H : DiagramFormula.ST B G) :
    (ruleAt φ ρ x H).satisfies ξ ↔ evalRule φ η (x.eval ξ) (H.eval ξ) := by
  rw [ruleAt,Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => φ.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro s v
    cases v with
    | here => rfl
    | there j => cases j with
      | here => rfl
      | there p => cases s <;> exact correct p

private def partialAt (φ : OpenFormula sig (N::S::F)) (ρ : Params B G F)
    (f o : DiagramFormula.ST B G) (t : NT B G) (H : DiagramFormula.ST B G) : Formula sig B G :=
  let x : NT (N::B) G := .bvar .here
  .forallE N (.imp (.disj (.equal x (t.weakenBound N)) (ltAt (f.weakenBound N) (o.weakenBound N) x (t.weakenBound N)))
    (.iff (memAt x (H.weakenBound N)) (ruleAt φ (fun v => (ρ v).weakenBound N) x (H.weakenBound N))))

private theorem partialAt_read (φ : OpenFormula sig (N::S::F)) (η : Env M [] F)
    (ξ : Env M B G) (ρ : Params B G F)
    (correct : ∀ {s} (v : Variable F s), (ρ v).eval ξ = η.freeVal v)
    (f o : DiagramFormula.ST B G) (t : NT B G) (H : DiagramFormula.ST B G) :
    (partialAt φ ρ f o t H).satisfies ξ ↔
      Partial ⟨f.eval ξ,o.eval ξ⟩ (evalRule φ η) (t.eval ξ) (H.eval ξ) := by
  apply forall_congr'
  intro x
  have eq (s) (v : Variable F s) : ((ρ v).weakenBound N).eval (ξ.pushBound x) = η.freeVal v := by
    rw [Term.eval_weakenBound,correct]
  simp only [Formula.satisfies, lt_read, Arguments.eval, Term.eval_weakenBound,
    ruleAt_read φ η (ξ.pushBound x) _ (eq _)]
  rfl

/-- Search for a partial solution through the index, optionally requiring
that the solution contains the index itself. The parameters of φ retain
their original order after the index, field and order arguments. -/
private def search (φ : OpenFormula sig (N::S::F)) (hit : Bool) : OpenFormula sig (N::S::S::F) :=
  let t : NT [S] (N::S::S::F) := .fvar .here
  let f : DiagramFormula.ST [S] (N::S::S::F) := .fvar (.there .here)
  let o : DiagramFormula.ST [S] (N::S::S::F) := .fvar (.there (.there .here))
  let H : DiagramFormula.ST [S] (N::S::S::F) := .bvar .here
  .existsE S (.conj (partialAt φ (fun v => .fvar (.there (.there (.there v)))) f o t H)
    (if hit then memAt t H else .truth))

private def chartEnv (A : Code M) (η : Env M [] F) := (η.pushFree (sort := S) A.order).pushFree (sort := S) A.field

private theorem search_read (φ : OpenFormula sig (N::S::F)) (η : Env M [] F)
    (A : Code M) (hit : Bool) (t : Num M) :
    (search φ hit).satisfies ((chartEnv A η).pushFree t) ↔
      ∃ H, Partial A (evalRule φ η) t H ∧ (if hit then member t H else True) := by
  apply exists_congr
  intro H
  apply and_congr
  · exact partialAt_read φ η _ _ (fun _ => rfl) _ _ _ _
  · cases hit <;> rfl

private def toggle (on : Bool) : OpenFormula sig [N,N,S] :=
  let x : NT [] [N,N,S] := .fvar .here
  let t : NT [] [N,N,S] := .fvar (.there .here)
  let U : DiagramFormula.ST [] [N,N,S] := .fvar (.there (.there .here))
  if on then .disj (.equal x t) (memAt x U) else .conj (.neg (.equal x t)) (memAt x U)

private theorem setBit (hM : Theory.Models M Z2) (U : Real M) (t : Num M) (P : Prop) :
    ∃ K : Real M, (member t K ↔ P) ∧ ∀ x, x ≠ t → (member x K ↔ member x U) := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) U).pushFree (sort := N) t
  by_cases hit : P
  · obtain ⟨K,k⟩ := DiagramColumns.comprehension_read (toggle true) (hM _ (.comprehension (toggle true))) η
    change ∀ x, member x K ↔ x = t ∨ member x U at k
    exact ⟨K,⟨fun _ => hit,fun _ => (k t).mpr (.inl rfl)⟩,fun x ne => (k x).trans (or_iff_right ne)⟩
  · obtain ⟨K,k⟩ := DiagramColumns.comprehension_read (toggle false) (hM _ (.comprehension (toggle false))) η
    change ∀ x, member x K ↔ x ≠ t ∧ member x U at k
    exact ⟨K,⟨fun h => (((k t).mp h).1 rfl).elim,fun p => (hit p).elim⟩,fun x ne => (k x).trans (and_iff_right ne)⟩

/-- U contains an index if some partial solution through that index
contains it. Agreement makes U coincide with *every* partial solution
where that solution is defined. -/
private theorem agreesWithUnion (hM : Theory.Models M Z2) {A : Code M} (minA : Minimum A)
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z)
    {rule : Num M → Real M → Prop} (same : Local A rule)
    {U : Real M} (union : ∀ x, member x U ↔ ∃ H, Partial A rule x H ∧ member x H)
    {t : Num M} (tf : member t A.field) {H : Real M} (sol : Partial A rule t H) :
    ∀ x, x = t ∨ A.lt x t → (member x U ↔ member x H) := by
  intro x hx
  have partialX : Partial A rule x H := hx.elim (fun eq => eq ▸ sol) (restrictPartial transA sol)
  have xf := hx.elim (fun e => e ▸ tf) (fun l => l.1)
  refine ⟨fun xu => ?_,fun xh => (union x).mpr ⟨H,partialX,xh⟩⟩
  obtain ⟨K,k,xk⟩ := (union x).mp xu
  exact (agreement hM minA transA same xf k partialX x (.inl rfl)).mp xk

/-- Any definable local operation has a fixed history on the field. One
set comprehension forms the union of all partial solutions. A least key
without a partial solution could be added to this union by setting one
bit, giving a partial solution through that very key. -/
theorem history (hM : Theory.Models M Z2) (A : Code M) (minA : Minimum A)
    (transA : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z)
    (irrefl : ∀ t, ¬A.lt t t) (φ : OpenFormula sig (N::S::F)) (η : Env M [] F)
    (same : Local A (evalRule φ η)) :
    ∃ U : Real M, ∀ t, member t A.field → (member t U ↔ evalRule φ η t U) := by
  let rule := evalRule φ η
  obtain ⟨U,found⟩ := DiagramColumns.comprehension_read (search φ true) (hM _ (.comprehension _)) (chartEnv A η)
  have union (x) : member x U ↔ ∃ H, Partial A rule x H ∧ member x H :=
    (found x).trans (search_read φ η A true x)
  have fixed (t : Num M) (tf : member t A.field) (has : ∃ H, Partial A rule t H) :
      member t U ↔ rule t U := by
    obtain ⟨H,h⟩ := has
    have agrees := agreesWithUnion hM minA transA same union tf h
    exact (agrees t (.inl rfl)).trans ((h t (.inl rfl)).trans (same t tf H U
      (fun x xt => (agrees x (.inr xt)).symm)))
  obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read (.neg (search φ false))
    (hM _ (.comprehension _)) (chartEnv A η)
  have missing (x) : member x D ↔ ¬∃ H, Partial A rule x H := by
    have eq := (search_read φ η A false x)
    simp only [Bool.false_eq_true, if_false, and_true] at eq
    exact (hD x).trans (not_congr eq)
  refine ⟨U,fun t tf => fixed t tf ?_⟩
  apply Classical.byContradiction
  intro no
  obtain ⟨p,pf,pD,least⟩ := minA D ⟨t,tf,(missing t).mpr no⟩
  obtain ⟨K,kp,rest⟩ := setBit hM U p (rule p U)
  have agrees {x} (xp : A.lt x p) := rest x (fun eq => irrefl p (eq ▸ xp))
  apply (missing p).mp pD
  refine ⟨K,fun x hx => ?_⟩
  rcases hx with rfl | xp
  · exact kp.trans (same x pf U K (fun z zx => (agrees zx).symm))
  · have has := Classical.byContradiction (fun bad => least x xp ((missing x).mpr bad))
    exact (agrees xp).trans ((fixed x xp.1 has).trans (same x xp.1 U K
      (fun z zx => (agrees (transA zx xp)).symm)))

open DiagramColumns (pair pairAt below belowAt below_read)

private def allMissing : OpenFormula sig [N,S] :=
  let x : NT [N] [N,S] := .bvar .here
  .forallE N (.imp (belowAt x (.fvar .here)) (.neg (memAt x (.fvar (.there .here)))))

/-- Every nonempty model set has a least numerical member. -/
theorem numberMinimum (hM : Theory.Models M Z2) (P : Real M) (nonempty : ∃ x, member x P) :
    ∃ x, member x P ∧ ∀ y, below y x → ¬member y P := by
  apply Classical.byContradiction
  intro none
  let η := (Env.empty (M := M)).pushFree (sort := S) P
  have vacant := DiagramColumns.inductionOnFormula hM allMissing η
    (fun k => ∀ y, below y k → ¬member y P) (by
      intro k
      simp only [allMissing,Formula.satisfies,below_read]
      rfl)
    (fun y hy => (DiagramColumns.below_zero hM y hy).elim) (by
      intro k ih y hy
      rcases (DiagramColumns.below_succ hM y k).mp hy with yk | rfl
      · exact ih y yk
      · exact fun hy => none ⟨y,hy,ih⟩)
  obtain ⟨x,hx⟩ := nonempty
  exact vacant (DiagramColumns.succ x) x ((DiagramColumns.below_succ hM x x).mpr (.inr rfl)) hx

/-- The native history address used by DiagramFormula.historyEntry. -/
def key (l x b : Num M) : Num M := pair l (pair x b)

private def keyAt (l x b : NT B F) : NT B F := pairAt l (pairAt x b)

private theorem key_inj (hM : Theory.Models M Z2) {l x b k y c : Num M}
    (same : key l x b = key k y c) : l = k ∧ x = y ∧ b = c := by
  obtain ⟨h₁,h₂⟩ := DiagramPairing.injective hM same
  exact ⟨h₁,DiagramPairing.injective hM h₂⟩

private abbrev w {s B F} (x : Term sig B F s) := x.weakenBound N
private abbrev w3 {s B F} (x : Term sig B F s) := w (w (w x))
private abbrev v0 {B F} : NT (N::B) F := .bvar .here
private abbrev v1 {B F} : NT (N::N::B) F := .bvar (.there .here)
private abbrev v2 {B F} : NT (N::N::N::B) F := .bvar (.there (.there .here))

private def decoded (z : NT B F) (body : Formula sig (N::N::N::B) F) : Formula sig B F :=
  .existsE N (.existsE N (.existsE N (.conj (.equal (w3 z) (keyAt v2 v1 v0)) body)))

private theorem decoded_read (ξ : Env M B F) (z : NT B F) (body : Formula sig (N::N::N::B) F) :
    (decoded z body).satisfies ξ ↔ ∃ l x b : Num M, z.eval ξ = key l x b ∧
      body.satisfies (((ξ.pushBound (sort := N) l).pushBound (sort := N) x).pushBound (sort := N) b) := by
  simp only [decoded, Formula.satisfies,w3,w,Term.eval_weakenBound]
  rfl

private def fieldKeys : OpenFormula sig [N,S] :=
  decoded (.fvar .here) (memAt v0 (.fvar (.there .here)))

private def precedes (W : Code M) (b k c l : Num M) : Prop :=
  W.lt b c ∨ (b = c ∧ below k l)

private def keyOrder : OpenFormula sig [N,N,S,S] :=
  let first : NT [] [N,N,S,S] := .fvar (.there .here)
  let second : NT [N,N,N] [N,N,S,S] := .fvar .here
  let field : DiagramFormula.ST [N,N,N,N,N,N] [N,N,S,S] := .fvar (.there (.there .here))
  let order : DiagramFormula.ST [N,N,N,N,N,N] [N,N,S,S] := .fvar (.there (.there (.there .here)))
  decoded first (decoded second (.disj (ltAt field order (w3 v0) v0)
    (.conj (.equal (w3 v0) v0) (belowAt (w3 v2) v2))))

private structure Keys (W A : Code M) : Prop where
  field : ∀ z, member z A.field ↔ ∃ l x b, z = key l x b ∧ member b W.field
  order : ∀ k x b l y c, A.lt (key k x b) (key l y c) ↔
    member b W.field ∧ member c W.field ∧ precedes W b k c l

private theorem codedKeys (hM : Theory.Models M Z2) (W : Code M) :
    ∃ A : Code M, Keys W A := by
  let η := (Env.empty (M := M)).pushFree (sort := S) W.field
  obtain ⟨F,hF⟩ := DiagramColumns.comprehension_read fieldKeys (hM _ (.comprehension fieldKeys)) η
  have field (z) : member z F ↔ ∃ l x b, z = key l x b ∧ member b W.field :=
    (hF z).trans (decoded_read _ _ _)
  have atKey l x b : member (key l x b) F ↔ member b W.field := by
    refine (field _).trans ⟨?_,fun hb => ⟨l,x,b,rfl,hb⟩⟩
    rintro ⟨k,y,c,eq,hc⟩
    exact (key_inj hM eq).2.2.symm ▸ hc
  let ξ := ((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree (sort := S) W.field
  obtain ⟨O,hO⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) keyOrder ξ
  refine ⟨⟨F,O⟩,field,?_⟩
  intro k x b l y c
  change (member _ F ∧ member _ F ∧ DiagramColumns.column O _ _) ↔ _
  rw [atKey,atKey,hO]
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  simp only [keyOrder,decoded_read,Formula.satisfies,lt_read,below_read,w3,w,Term.eval_weakenBound]
  change (∃ k' x' b', key k x b = key k' x' b' ∧
    ∃ l' y' c', key l y c = key l' y' c' ∧ precedes W b' k' c' l') ↔ precedes W b k c l
  constructor
  · rintro ⟨k',x',b',eq,l',y',c',eq',h⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_inj hM eq
    obtain ⟨rfl,rfl,rfl⟩ := key_inj hM eq'
    exact h
  · intro h
    exact ⟨k,x,b,rfl,l,y,c,rfl,h⟩

private def presentEndpoint : OpenFormula sig [N,S] :=
  let b : NT [N,N] [N,S] := .fvar .here
  .existsE N (.existsE N (memAt (keyAt v1 v0 b) (.fvar (.there .here))))

private def presentRow : OpenFormula sig [N,N,S] :=
  let l : NT [N] [N,N,S] := .fvar .here
  let b : NT [N] [N,N,S] := .fvar (.there .here)
  .existsE N (memAt (keyAt l v0 b) (.fvar (.there (.there .here))))

private theorem keyMinimum (hM : Theory.Models M Z2) {W A : Code M}
    (minW : Minimum W) (keys : Keys W A) : Minimum A := by
  rintro P ⟨z,zf,zh⟩
  obtain ⟨k₀,x₀,b₀,rfl,bf₀⟩ := (keys.field z).mp zf
  let η := (Env.empty (M := M)).pushFree (sort := S) P
  obtain ⟨E,hE⟩ := DiagramColumns.comprehension_read presentEndpoint (hM _ (.comprehension presentEndpoint)) η
  change ∀ b, member b E ↔ ∃ k x, member (key k x b) P at hE
  obtain ⟨b,bf,eb,leastB⟩ := minW E ⟨b₀,bf₀,(hE b₀).mpr ⟨k₀,x₀,zh⟩⟩
  obtain ⟨k₁,x₁,hx₁⟩ := (hE b).mp eb
  obtain ⟨R,hR⟩ := DiagramColumns.comprehension_read presentRow (hM _ (.comprehension presentRow))
    (η.pushFree (sort := N) b)
  change ∀ k, member k R ↔ ∃ x, member (key k x b) P at hR
  obtain ⟨k,rk,leastK⟩ := numberMinimum hM R ⟨k₁,(hR k₁).mpr ⟨x₁,hx₁⟩⟩
  obtain ⟨x,p⟩ := (hR k).mp rk
  refine ⟨key k x b,(keys.field _).mpr ⟨k,x,b,rfl,bf⟩,p,?_⟩
  intro u lt hu
  obtain ⟨l,y,c,rfl,_⟩ := (keys.field u).mp lt.1
  rcases ((keys.order ..).mp lt).2.2 with cb | ⟨rfl,lk⟩
  · exact leastB c cb ((hE c).mpr ⟨l,y,hu⟩)
  · exact leastK l lk ((hR l).mpr ⟨y,hu⟩)

private theorem keyTrans (hM : Theory.Models M Z2) {W A : Code M}
    (transW : ∀ {x y z}, W.lt x y → W.lt y z → W.lt x z) (keys : Keys W A)
    {u v w : Num M} (uv : A.lt u v) (vw : A.lt v w) : A.lt u w := by
  obtain ⟨k,x,b,rfl,bf⟩ := (keys.field u).mp uv.1
  obtain ⟨l,y,c,rfl,_⟩ := (keys.field v).mp vw.1
  obtain ⟨m,z,d,rfl,df⟩ := (keys.field w).mp vw.2.1
  refine (keys.order ..).mpr ⟨bf,df,?_⟩
  rcases ((keys.order ..).mp uv).2.2 with bc | ⟨rfl,kl⟩ <;>
    rcases ((keys.order ..).mp vw).2.2 with cd | ⟨rfl,lm⟩
  · exact .inl (transW bc cd)
  · exact .inl bc
  · exact .inl cd
  · exact .inr ⟨rfl,DiagramPairing.below_trans hM kl lm⟩

private theorem keyIrrefl (hM : Theory.Models M Z2) {A : Code M} (minA : Minimum A)
    (z : Num M) : ¬A.lt z z := by
  intro zz
  let singleton : OpenFormula sig [N,N] := .equal (.fvar .here) (.fvar (.there .here))
  obtain ⟨P,hP⟩ := DiagramColumns.comprehension_read singleton (hM _ (.comprehension singleton))
    ((Env.empty (M := M)).pushFree (sort := N) z)
  change ∀ i, member i P ↔ i = z at hP
  obtain ⟨k,_,hk,minK⟩ := minA P ⟨z,zz.1,(hP z).mpr rfl⟩
  obtain rfl := (hP k).mp hk
  exact minK _ zz hk

private abbrev rowBindings : Substitution sig [] (N::DiagramFormula.Parameters) [N,N,N] [N,S,N,S] :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => v1
    | .there .here => v0
    | .there (.there .here) => v2
    | .there (.there (.there .here)) => .fvar (.there (.there .here))
    | .there (.there (.there (.there .here))) => .fvar (.there (.there (.there .here)))
    | .there (.there (.there (.there (.there .here)))) => .fvar (.there .here))

private def rowRule : OpenFormula sig [N,S,N,S] :=
  decoded (.fvar .here) (GraphRow.rowStep.substitute rowBindings)

private def rowParams (h : Num M) (o : Real M) := ((Env.empty (M := M)).pushFree (sort := S) o).pushFree (sort := N) h

private theorem rowRule_read (hM : Theory.Models M Z2) (h : Num M) (o H : Real M) (k x b : Num M) :
    evalRule rowRule (rowParams h o) (key k x b) H ↔
      GraphRow.rowStep.satisfies (DiagramFormula.assignment x b k h o H) := by
  unfold evalRule rowRule
  rw [decoded_read]
  have reading (l z c : Num M) :
      (GraphRow.rowStep.substitute rowBindings).satisfies
        ((((((rowParams h o).pushFree (sort := S) H).pushFree (sort := N) (key k x b)).pushBound
          (sort := N) l).pushBound (sort := N) z).pushBound (sort := N) c) ↔
      GraphRow.rowStep.satisfies (DiagramFormula.assignment z c l h o H) := by
    rw [Formula.satisfies_substitute]
    apply Iff.of_eq
    apply congrArg (fun e => GraphRow.rowStep.satisfies e)
    apply Env.ext
    · intro _ v; cases v
    · intro s v
      cases v with
      | here => rfl
      | there v => cases v with
        | here => rfl
        | there v => cases v with
          | here => rfl
          | there v => cases v with
            | here => rfl
            | there v => cases v with
              | here => rfl
              | there v => cases v with
                | here => rfl
                | there v => cases v
  constructor
  · rintro ⟨l,z,c,eq,value⟩
    obtain ⟨rfl,rfl,rfl⟩ := key_inj hM eq
    exact (reading _ _ _).mp value
  · exact fun value => ⟨k,x,b,rfl,(reading _ _ _).mpr value⟩

/-- The ordinary row history inside this model, at every numerical row
and every point of the endpoint order. The input graph o represents the
field-guarded strict order, so extra pairs outside the field are immaterial. -/
def RowsOn (W : Code M) (h : Num M) (o H : Real M) : Prop :=
  ∀ b, member b W.field → ∀ k x, DiagramFormula.historyEntry H k x b ↔
    GraphRow.rowStep.satisfies (DiagramFormula.assignment x b k h o H)

private theorem rowLocal (hM : Theory.Models M Z2) {A W : Code M} (keys : Keys W A)
    (h : Num M) (o : Real M) (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) :
    Local A (evalRule rowRule (rowParams h o)) := by
  intro t tf H K agree
  obtain ⟨k,x,b,rfl,bf⟩ := (keys.field t).mp tf
  apply (rowRule_read hM h o H k x b).trans
  apply Iff.trans _ (rowRule_read hM h o K k x b).symm
  apply GraphRow.rowStep_local
  intro l z c previous
  have before : member c W.field ∧ precedes W c l b k := by
    rcases previous with cb | ⟨rfl,lk⟩
    · have lt := (order c b).mp cb
      exact ⟨lt.1,.inl lt⟩
    · exact ⟨bf,.inr ⟨rfl,lk⟩⟩
  exact agree (key l z c) ((keys.order ..).mpr ⟨before.1,bf,before.2⟩)

theorem rowHistory (hM : Theory.Models M Z2) (W : Code M) (wo : OrdinalChart.IsWellOrder W)
    (h : Num M) (o : Real M) (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) :
    ∃ H : Real M, RowsOn W h o H := by
  obtain ⟨A,keys⟩ := codedKeys hM W
  have minA := keyMinimum hM wo.minimum keys
  have same := rowLocal hM keys h o order
  obtain ⟨H,hH⟩ := history hM A minA (keyTrans hM wo.trans keys) (keyIrrefl hM minA) rowRule (rowParams h o) same
  exact ⟨H,fun b bf k x => (hH _ ((keys.field _).mpr ⟨k,x,b,rfl,bf⟩)).trans (rowRule_read hM h o H k x b)⟩

private def onField : OpenFormula sig [N,N,S,S] :=
  ltAt (.fvar (.there (.there .here))) (.fvar (.there (.there (.there .here)))) (.fvar (.there .here)) (.fvar .here)

/-- Every coded well-order supplies its guarded order graph and its ordinary
row history. No externally well-founded order on the model's numbers is used. -/
theorem rows (hM : Theory.Models M Z2) (W : Code M) (wo : OrdinalChart.IsWellOrder W) (h : Num M) :
    ∃ o H : Real M, (∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y) ∧ RowsOn W h o H := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) W.order).pushFree (sort := S) W.field
  obtain ⟨o,ho⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) onField η
  have order (x y) : DiagramFormula.labelLess o x y ↔ W.lt x y := ho x y
  obtain ⟨H,hH⟩ := rowHistory hM W wo h o order
  exact ⟨o,H,order,hH⟩

/-- On a fixed chart all guarded order graphs and recursion histories
give the same answers. The lower argument x may be any model number. -/
theorem rows_unique (hM : Theory.Models M Z2) {W : Code M} (wo : OrdinalChart.IsWellOrder W)
    {h : Num M} {o o' H K : Real M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (order' : ∀ x y, DiagramFormula.labelLess o' x y ↔ W.lt x y)
    (left : RowsOn W h o H) (right : RowsOn W h o' K) :
    ∀ b, member b W.field → ∀ k x,
      DiagramFormula.historyEntry H k x b ↔ DiagramFormula.historyEntry K k x b := by
  obtain ⟨A,keys⟩ := codedKeys hM W
  have norm (x y) := (order' x y).trans (order x y).symm
  have right' : RowsOn W h o K := fun b bf k x => (right b bf k x).trans
    (GraphRow.rowStep_order_congr x b k h o' o K norm)
  let rule := evalRule rowRule (rowParams h o)
  have through {Y} (ys : RowsOn W h o Y) {t} (tf : member t A.field) : Partial A rule t Y := by
    intro u hu
    have uf := hu.elim (fun e => e ▸ tf) (fun l => l.1)
    obtain ⟨k,x,b,rfl,bf⟩ := (keys.field _).mp uf
    exact (ys b bf k x).trans (rowRule_read hM h o Y k x b).symm
  intro b bf k x
  have tf := (keys.field _).mpr ⟨k,x,b,rfl,bf⟩
  exact agreement hM (keyMinimum hM wo.minimum keys) (keyTrans hM wo.trans keys)
    (rowLocal hM keys h o order) tf (through left tf) (through right' tf) (key k x b) (.inl rfl)

private def keyStepAt (z h : NT B F) (o H : DiagramFormula.ST B F) : Formula sig B F :=
  let ρ : Params B F [N,S] := fun v => match v with
    | .here => h | .there .here => o
  ruleAt rowRule ρ z H

private theorem keyStep_read (ξ : Env M B F) (z h : NT B F) (o H : DiagramFormula.ST B F) :
    (keyStepAt z h o H).satisfies ξ ↔ evalRule rowRule (rowParams (h.eval ξ) (o.eval ξ)) (z.eval ξ) (H.eval ξ) := by
  unfold keyStepAt
  refine ruleAt_read rowRule (rowParams (h.eval ξ) (o.eval ξ)) ξ _ ?_ z H
  intro s v
  cases v with
  | here => rfl
  | there v => cases v with
    | here => rfl
    | there v => cases v

/-- The first conjunct checks the guarded order graph on every pair.
The second asserts the recursion equation at every chart key. -/
def historyAt (field edge : DiagramFormula.ST B F) (height : NT B F)
    (o H : DiagramFormula.ST B F) : Formula sig B F :=
  let guarded := Formula.forallE N (.forallE N (.iff (DiagramColumns.columnAt (w (w o)) v1 v0)
    (ltAt (w (w field)) (w (w edge)) v1 v0)))
  let z := keyAt v2 v1 v0
  .conj guarded (.forallE N (.forallE N (.forallE N (.imp (memAt v0 (w3 field))
    (.iff (memAt z (w3 H)) (keyStepAt z (w3 height) (w3 o) (w3 H)))))))

theorem history_read (hM : Theory.Models M Z2) (ξ : Env M B F) (field edge : DiagramFormula.ST B F)
    (height : NT B F) (o H : DiagramFormula.ST B F) :
    (historyAt field edge height o H).satisfies ξ ↔
      (∀ x y, DiagramFormula.labelLess (o.eval ξ) x y ↔ (Code.mk (field.eval ξ) (edge.eval ξ)).lt x y) ∧
        RowsOn ⟨field.eval ξ,edge.eval ξ⟩ (height.eval ξ) (o.eval ξ) (H.eval ξ) := by
  let W : Code M := ⟨field.eval ξ,edge.eval ξ⟩
  simp only [historyAt, Formula.satisfies, lt_read, DiagramColumns.column_read, w3,w,
    keyStep_read, Term.eval_weakenBound,memAt,Arguments.eval]
  apply and_congr Iff.rfl
  change (∀ k x b, member b W.field → (DiagramFormula.historyEntry (H.eval ξ) k x b ↔
    evalRule rowRule (rowParams (height.eval ξ) (o.eval ξ)) (key k x b) (H.eval ξ))) ↔ _
  simp only [rowRule_read hM]
  exact ⟨fun h b bf k x => h k x b bf, fun h k x b bf => h b bf k x⟩

private def bitAt (H : DiagramFormula.ST B F) (k x b : NT B F) : Formula sig B F :=
  memAt (keyAt k x b) H

private theorem bit_read (ξ : Env M B F) (H : DiagramFormula.ST B F) (k x b : NT B F) :
    (bitAt H k x b).satisfies ξ ↔ DiagramFormula.historyEntry (H.eval ξ) (k.eval ξ) (x.eval ξ) (b.eval ξ) := Iff.rfl

/-- Ordinary row predicate with all its history and order-graph choices
quantified in the native language. A field endpoint determines a unique
answer by rows_unique. -/
def ordinaryAt (field edge : DiagramFormula.ST B F) (h k x b : NT B F) : Formula sig B F :=
  let lift {s} (t : Term sig B F s) := (t.weakenBound S).weakenBound S
  let o : DiagramFormula.ST (S::S::B) F := .bvar (.there .here)
  let H : DiagramFormula.ST (S::S::B) F := .bvar .here
  .existsE S (.existsE S (.conj (historyAt (lift field) (lift edge) (lift h) o H)
    (bitAt H (lift k) (lift x) (lift b))))

theorem ordinary_read (hM : Theory.Models M Z2) (ξ : Env M B F) (field edge : DiagramFormula.ST B F)
    (h k x b : NT B F) (wo : OrdinalChart.IsWellOrder ⟨field.eval ξ,edge.eval ξ⟩)
    (bf : member (b.eval ξ) (field.eval ξ)) {o H : Real M}
    (order : ∀ x y, DiagramFormula.labelLess o x y ↔ (Code.mk (field.eval ξ) (edge.eval ξ)).lt x y)
    (hist : RowsOn ⟨field.eval ξ,edge.eval ξ⟩ (h.eval ξ) o H) :
    (ordinaryAt field edge h k x b).satisfies ξ ↔ DiagramFormula.historyEntry H (k.eval ξ) (x.eval ξ) (b.eval ξ) := by
  simp only [ordinaryAt, Formula.satisfies, history_read hM, bit_read, Term.eval_weakenBound]
  constructor
  · rintro ⟨o',K,⟨ord',hk⟩,yes⟩
    exact (rows_unique hM wo ord' order hk hist _ bf _ _).mp yes
  · intro yes
    exact ⟨o,H,⟨order,hist⟩,yes⟩

end Z2BM4.DiagramRecursion
