import Z2BM4.Converse.FirstGap

/-! From local decreases of a definable set of admissible bounds to a
minimum for the internally finite path relation. The chart minimum applies
to the set of all attained bounds. No sequence of optimal labelings or
representative ordinals has to be chosen. -/
namespace Z2BM4.DiagramRanking

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real below belowAt member column columnAt zero succ)
open OrdinalChart (Code IsWellOrder)
universe u
variable {M : Structure.{0,0,0,u} sig}

private abbrev bv {B F : SortContext sig} {k} (v : Variable B k) : Term sig B F k := .bvar v
private abbrev fv {B F : SortContext sig} {k} (v : Variable F k) : Term sig B F k := .fvar v
private abbrev wk {B F : SortContext sig} {k} (v : Term sig B F k) := v.weakenBound N
private abbrev mem (x : NT B F) (P : DiagramFormula.ST B F) : Formula sig B F := .rel () (.cons x (.cons P .nil))

/-- The index of a bound may depend on the actual labeling used at x.
Every successor must admit a labeling below that particular bound. -/
def Decreases (W : Code M) (E : Num M → Num M → Prop) (rank : Real M) :=
  ∀ x a, member a W.field → column rank x a → ∀ y, E y x → ∃ b, W.lt b a ∧ column rank y b

private def attained : OpenFormula sig [N,S,S] :=
  .existsE N (.conj (mem (bv .here) (fv (.there .here))) (columnAt (fv (.there (.there .here))) (bv .here) (fv .here)))

/-- A nonempty set with one ranked member has a minimal element. -/
theorem minimum (hM : Theory.Models M Z2) (W : Code M) (wo : IsWellOrder W) {E rank}
    (drop : Decreases W E rank) (P : Real M)
    (start : ∃ x a, member x P ∧ member a W.field ∧ column rank x a) :
    ∃ x, member x P ∧ ∀ y, E y x → ¬member y P := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) rank).pushFree (sort := S) P
  obtain ⟨A,exactA⟩ := DiagramColumns.comprehension_read attained (hM _ (.comprehension _)) η
  have hit a : member a A ↔ ∃ x, member x P ∧ column rank x a := exactA a
  obtain ⟨u,b,up,bf,ub⟩ := start
  obtain ⟨a,af,ah,least⟩ := wo.minimum A ⟨b,bf,(hit b).mpr ⟨u,up,ub⟩⟩
  obtain ⟨x,xp,xa⟩ := (hit a).mp ah
  refine ⟨x,xp,fun y yx yp => ?_⟩
  obtain ⟨c,ca,yc⟩ := drop x a af xa y yx
  exact least c ca ((hit c).mpr ⟨y,yp,yc⟩)

private def rangeAt : OpenFormula sig [N,S] :=
  .existsE N (columnAt (fv (.there .here)) (bv .here) (fv .here))

/-- No total internal descending chain can have even one ranked state. -/
theorem noChain (hM : Theory.Models M Z2) (W : Code M) (wo : IsWellOrder W) {E rank}
    (drop : Decreases W E rank) (T : Real M) (total : ∀ i, ∃ x, column T i x)
    (step : ∀ i x y, column T i x → column T (succ i) y → E y x)
    (start : ∃ i x a, column T i x ∧ member a W.field ∧ column rank x a) : False := by
  obtain ⟨P,p⟩ := DiagramColumns.comprehension_read rangeAt (hM _ (.comprehension _)) ((Env.empty (M := M)).pushFree T)
  have reaches x : member x P ↔ ∃ i, column T i x := p x
  obtain ⟨i,x,a,ix,af,xa⟩ := start
  obtain ⟨z,zp,least⟩ := minimum hM W wo drop P ⟨x,a,(reaches x).mpr ⟨i,ix⟩,af,xa⟩
  obtain ⟨k,kz⟩ := (reaches z).mp zp
  obtain ⟨v,kv⟩ := total (succ k)
  exact least v (step k z v kz kv) ((reaches v).mpr ⟨succ k,kv⟩)

private def aboveAt : OpenFormula sig [N,S,S] :=
  .disj (mem (fv .here) (fv (.there .here))) (.existsE N (.conj (mem (bv .here) (fv (.there .here)))
    (columnAt (fv (.there (.there .here))) (bv .here) (fv .here))))

/-- Apply the minimum result to the intermediate states above P. The only
decomposition of a path needed here is its actual last edge. -/
theorem pathMinimum (hM : Theory.Models M Z2) (W : Code M) (wo : IsWellOrder W) {E rank}
    (drop : Decreases W E rank) (paths : Real M)
    (peel : ∀ p x, column paths p x → ∃ z, (p = z ∨ column paths p z) ∧ E z x)
    (P : Real M) (start : ∃ x a, member x P ∧ member a W.field ∧ column rank x a) :
    ∃ x, member x P ∧ ∀ y, column paths y x → ¬member y P := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) paths).pushFree (sort := S) P
  obtain ⟨Q,exactQ⟩ := DiagramColumns.comprehension_read aboveAt (hM _ (.comprehension _)) η
  have above x : member x Q ↔ member x P ∨ ∃ p, member p P ∧ column paths p x := exactQ x
  obtain ⟨r,a,rp,af,ra⟩ := start
  obtain ⟨x,xq,least⟩ := minimum hM W wo drop Q ⟨r,a,(above r).mpr (.inl rp),af,ra⟩
  have front y (path : column paths y x) (yp : member y P) : False := by
    obtain ⟨z,yz,zx⟩ := peel y x path
    apply least z zx ((above z).mpr ?_)
    rcases yz with rfl | path'
    · exact .inl yp
    · exact .inr ⟨y,yp,path'⟩
  refine ⟨x,?_,front⟩
  rcases (above x).mp xq with yes | ⟨y,yp,path⟩
  · exact yes
  · exact (front y path yp).elim

/-- Beta-coded path, written in increasing order from its descendant y to
its ancestor x. Functionality is required of the numerical entry code.
Consequently peeling a path needs no arithmetic coding axiom. -/
def Path (E : Num M → Num M → Prop) (y x : Num M) : Prop :=
  ∃ n w, n ≠ zero M ∧
    (∀ i a b, DiagramFormula.EntryValue w i a → DiagramFormula.EntryValue w i b → a = b) ∧
    DiagramFormula.EntryValue w (zero M) y ∧ DiagramFormula.EntryValue w n x ∧
    ∀ i, below i n → ∃ a b, DiagramFormula.EntryValue w i a ∧ DiagramFormula.EntryValue w (succ i) b ∧ E a b

theorem peelPath (hM : Theory.Models M Z2) {E} {y x : Num M} (p : Path E y x) :
    ∃ z, (y=z ∨ Path E y z) ∧ E z x := by
  obtain ⟨n,w,pos,fn,start,finish,step⟩ := p
  have pred : ∀ n : Num M, n = zero M ∨ ∃ k, n = succ k := hM _ .predecessor
  rcases pred n with eq | ⟨k,rfl⟩
  · exact (pos eq).elim
  obtain ⟨z,b,kz,kb,edge⟩ := step k ((DiagramColumns.below_succ hM k k).mpr (.inr rfl))
  refine ⟨z,?_,(fn _ _ _ kb finish) ▸ edge⟩
  by_cases kz0 : k = zero M
  · exact .inl (fn _ _ _ start (kz0 ▸ kz))
  · exact .inr ⟨k,w,kz0,fn,start,kz,fun i hi => step i ((DiagramColumns.below_succ hM i k).mpr (.inl hi))⟩


private abbrev zeroAt : NT B F := Term.app (σ := sig) Func.zero .nil
private abbrev succAt (x : NT B F) : NT B F := Term.app (σ := sig) Func.succ (.cons x .nil)

def functionalAt (w : NT B F) : Formula sig B F :=
  .forallE N <| .forallE N <| .forallE N <|
    let i := bv (.there (.there .here))
    let a := bv (.there .here)
    let b := bv .here
    let v := wk (wk (wk w))
    .imp (DiagramFormula.entry v i a) (.imp (DiagramFormula.entry v i b) (.equal a b))

theorem functional_read (w : NT B F) (η : Env M B F) :
    (functionalAt w).satisfies η ↔ ∀ i a b, DiagramFormula.EntryValue (w.eval η) i a →
      DiagramFormula.EntryValue (w.eval η) i b → a = b := by
  simp only [functionalAt,Formula.satisfies,DiagramFormula.entry_read,wk,Term.eval_weakenBound]
  rfl

private def stepsAt (E : DiagramFormula.ST B F) (n w : NT B F) : Formula sig B F :=
  .forallE N <| .imp (belowAt (bv .here) (wk n)) <| .existsE N <| .existsE N <|
    let i := bv (.there (.there .here))
    let a := bv (.there .here)
    let b := bv .here
    let v := wk (wk (wk w))
    .conj (DiagramFormula.entry v i a) (.conj (DiagramFormula.entry v (succAt i) b) (columnAt (wk (wk (wk E))) a b))

private theorem steps_read (E : DiagramFormula.ST B F) (n w : NT B F) (η : Env M B F) :
    (stepsAt E n w).satisfies η ↔ ∀ i, below i (n.eval η) → ∃ a b, DiagramFormula.EntryValue (w.eval η) i a ∧
      DiagramFormula.EntryValue (w.eval η) (succ i) b ∧ column (E.eval η) a b := by
  simp only [stepsAt,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,DiagramColumns.column_read,wk,Term.eval_weakenBound]
  rfl

def pathAt (E : DiagramFormula.ST B F) (y x : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <|
    let n := bv (.there .here)
    let w := bv .here
    .conj (.neg (.equal n zeroAt)) <| .conj (functionalAt w) <|
    .conj (DiagramFormula.entry w zeroAt (wk (wk y))) <|
    .conj (DiagramFormula.entry w n (wk (wk x))) (stepsAt (wk (wk E)) n w)

theorem path_read (E : DiagramFormula.ST B F) (y x : NT B F) (η : Env M B F) :
    (pathAt E y x).satisfies η ↔ Path (column (E.eval η)) (y.eval η) (x.eval η) := by
  simp only [pathAt,Formula.satisfies,functional_read,DiagramFormula.entry_read,steps_read,wk,Term.eval_weakenBound]
  rfl

/-- The comparison may have arbitrarily long nonstandard path witnesses.
Only local expansion descent is required. -/
theorem finitePathMinimum (hM : Theory.Models M Z2) (W : Code M) (wo : IsWellOrder W) (E : Real M) {rank}
    (drop : Decreases W (column E) rank) (P : Real M)
    (start : ∃ x a, member x P ∧ member a W.field ∧ column rank x a) :
    ∃ x, member x P ∧ ∀ y, Path (column E) y x → ¬member y P := by
  let φ : OpenFormula sig [N,N,S] := pathAt (fv (.there (.there .here))) (fv .here) (fv (.there .here))
  obtain ⟨T,t⟩ := FirstGap.graphOfFormula hM φ ((Env.empty (M := M)).pushFree E)
  have path p x : column T p x ↔ Path (column E) p x := (t p x).trans (path_read ..)
  obtain ⟨x,xp,least⟩ := pathMinimum hM W wo drop T (fun p x edge => by
    obtain ⟨z,yz,zx⟩ := peelPath hM ((path p x).mp edge)
    exact ⟨z,yz.imp_right (path p z).mpr,zx⟩) P start
  exact ⟨x,xp,fun y subpath => least y ((path y x).mpr subpath)⟩

end Z2BM4.DiagramRanking
