import Z2BM4.Source.IntrinsicReceiptHistory

namespace Item1IntrinsicSourceRanking

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicQuantified (N S)

open Item1IntrinsicDescriptor (Code)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicTokenOrigin (External)

open Item1IntrinsicSourceTree (Permits SourcedWith)

open Item1IntrinsicLinkedExecution (Answer Linked Run fetch)

open Item1IntrinsicReceiptHistory (EnvSeen advanceHistory replies nextAuthorized)

variable {I : Structure sig} {V H : Nat} {src : NameSource I} {P : I.Carrier S} {R : I.Carrier N → I.Carrier N → Prop}

/-- The youngest element appears first. Only consecutive elements must be
related, so the simulation does not require transitivity of the source. -/
def Descending {X : Type} (R : X → X → Prop) : List X → Prop
  | [] | [_] => True
  | x::y::past => R x y ∧ Descending R (y::past)

/-- For a receipt in the old list, find its immediately younger neighbor in
the extension. This includes the old tip, whose neighbor is the new element. -/
theorem neighbor {X : Type} {R : X → X → Prop} {past : List X} {y x : X}
    (chain : Descending R (y::past)) (seen : x ∈ past) : ∃ z ∈ y::past, R z x := by
  induction past generalizing y with
  | nil => cases seen
  | cons a rest ih =>
    rcases List.mem_cons.mp seen with rfl | old
    · exact ⟨y,List.mem_cons_self,chain.1⟩
    · obtain ⟨z,located,edge⟩ := ih chain.2 old
      exact ⟨z,List.mem_cons_of_mem y located,edge⟩

private theorem chooseRunAnswer {wf wide ext} {initial q : Linked src V H P R}
    (trace : Run wf wide ext initial q) (empty : EnvSeen P [] initial.state.env)
    {past : List (I.Carrier N)} (covered : ∀ n ∈ replies trace List.nil, n ∈ past)
    {y : I.Carrier N} (chain : Descending R (y::past)) {d}
    (code : Code I V q.state.context d) (issued : q.state.pc=⟨d,code⟩) :
    ∃ a : Answer code, ∀ n ∈ advanceHistory code a (replies trace List.nil), n ∈ y::past := by
  cases code with
  | first =>
    refine ⟨y,fun n h => ?_⟩
    rcases List.mem_cons.mp h with rfl | old
    · exact List.mem_cons_self
    · exact List.mem_cons_of_mem y (covered n old)
  | next T x token branch =>
    obtain ⟨_,same,actual⟩ := nextAuthorized trace empty token branch issued
    obtain ⟨z,found,edge⟩ := neighbor chain (covered x actual)
    refine ⟨⟨z,same.symm ▸ edge⟩,fun n h => ?_⟩
    rcases List.mem_cons.mp h with rfl | old
    · exact found
    · exact List.mem_cons_of_mem y (covered n old)
  | call | alloc | allocBatch | fresh | pack | unpack =>
    exact ⟨(),fun n h => List.mem_cons_of_mem y (covered n h)⟩

/-- Extend the actual execution, retaining all answers in its complete
request log. An answer remains covered even after its last live reference
has been discarded by the evaluator. -/
theorem advanceRun {wf wide ext} {initial q : Linked src V H P R}
    (trace : Run wf wide ext initial q) (empty : EnvSeen P [] initial.state.env)
    {past : List (I.Carrier N)} (covered : ∀ n ∈ replies trace List.nil, n ∈ past)
    {y : I.Carrier N} (chain : Descending R (y::past)) :
    ∃ a : Answer q.state.pc.2,
      (∀ n ∈ replies (trace.step a) List.nil, n ∈ y::past) ∧
      GeneratedStrictDescent ((fetch wf wide ext q).resume a).state.world.matrix q.state.world.matrix := by
  obtain ⟨a,fit⟩ := chooseRunAnswer trace empty covered chain q.state.pc.2 rfl
  let b := fetch wf wide ext q
  exact ⟨a,fit,b.shared a ▸ b.down⟩

/-- At x take the least matrix of an actual state reached on a compatible
source descent ending at x. Extending a state which attains this minimum
gives a strictly smaller matrix at every y with R y x. -/
theorem rankFromEntry (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent)
    (wide : V<H) (ext : External src P) (initial : Linked src V H P R)
    (empty : EnvSeen P [] initial.state.env) :
    ∃ f : I.Carrier N → GeneratedArray,
      (∀ x, GeneratedStrictDescent (f x) initial.state.world.matrix) ∧
      ∀ {x y}, R y x → GeneratedStrictDescent (f y) (f x) := by
  classical
  let wf := wo.wellFounded
  let atTip (x : I.Carrier N) (matrix : GeneratedArray) : Prop :=
    ∃ (past : List (I.Carrier N)) (q : Linked src V H P R) (trace : Run wf wide ext initial q),
      Descending R (x::past) ∧ (∀ n ∈ replies trace List.nil, n ∈ x::past) ∧ q.state.world.matrix=matrix
  have singleton (x : I.Carrier N) : ∃ a, atTip x a ∧ GeneratedStrictDescent a initial.state.world.matrix := by
    let path : Run wf wide ext initial initial := .nil
    have none : ∀ n ∈ replies path List.nil, n ∈ ([] : List (I.Carrier N)) := fun _ h => h
    obtain ⟨a,seen,down⟩ := advanceRun path empty none (show Descending R [x] from trivial)
    let out := (fetch wf wide ext initial).resume a
    exact ⟨out.state.world.matrix,⟨List.nil,out,path.step a,trivial,seen,rfl⟩,down⟩
  have least (x : I.Carrier N) := Item1Reduction.least_label wo (atTip x)
    (let ⟨a,found,_⟩ := singleton x; ⟨a,found⟩)
  let f (x : I.Carrier N) := (least x).choose
  have lower {x : I.Carrier N} {b c : GeneratedArray} (atB : atTip x b)
      (down : GeneratedStrictDescent b c) : GeneratedStrictDescent (f x) c := by
    rcases (least x).choose_spec.2 b atB with eq | lt
    · exact (show f x=b from eq).symm ▸ down
    · exact wo.transitive lt down
  refine ⟨f,fun x => ?_,?_⟩
  · obtain ⟨b,atB,down⟩ := singleton x
    exact lower atB down
  · intro x y edge
    obtain ⟨past,q,path,chain,seen,atMin⟩ := (least x).choose_spec.1
    have longer : Descending R (y::x::past) := ⟨edge,chain⟩
    obtain ⟨answer,kept,down⟩ := advanceRun path empty seen longer
    let out := (fetch wf wide ext q).resume answer
    have reached : atTip y out.state.world.matrix := ⟨x::past,out,path.step answer,longer,kept,rfl⟩
    exact (show q.state.world.matrix=f x from atMin) ▸ lower reached down

/-- The code and V are fixed before any oracle replies. The only assumptions
about the machine input are that the code is closed and every request uses
the designated external name and comparison. -/
theorem rankClosed (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (src : NameSource I)
    {P : I.Carrier S} {R : I.Carrier N → I.Carrier N → Prop} (ext : External src P)
    (V d : Nat) (code : Code I V [] d) (allowed : SourcedWith (Permits P R) code) :
    ∃ f : I.Carrier N → GeneratedArray,
      (∀ x, GeneratedStrictDescent (f x) (Item1Reduction.Oracle.seedMatrix (V+3))) ∧
      ∀ {x y}, R y x → GeneratedStrictDescent (f y) (f x) := by
  let start := Item1IntrinsicLinkedExecution.start src V d code allowed
  have noTokens : EnvSeen P [] start.state.env := by rintro _ ⟨i,h⟩; cases i <;> contradiction
  obtain ⟨f,bound,mono⟩ := rankFromEntry wo (Nat.lt_succ_self V) ext start noTokens
  exact ⟨f,fun x => (bound x).trans (Item1IntrinsicFueledExecution.startBelow src V d code),@mono⟩

/-- For a linear source presentation the ranking is an order embedding into
the strict initial segment. Source well-foundedness follows from the target. -/
theorem embedClosed (wo : StrictWellOrder GeneratedArray GeneratedStrictDescent) (src : NameSource I)
    {P : I.Carrier S} {R : I.Carrier N → I.Carrier N → Prop}
    (total : ∀ x y, x=y ∨ R x y ∨ R y x) (ext : External src P)
    (V d : Nat) (code : Code I V [] d) (allowed : SourcedWith (Permits P R) code) :
    ∃ f : I.Carrier N → {a : GeneratedArray // GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (V+3))},
      (∀ x y, f x=f y → x=y) ∧ ∀ x y, R x y ↔ GeneratedStrictDescent (f x).val (f y).val := by
  obtain ⟨g,bound,mono⟩ := rankClosed wo src ext V d code allowed
  let f (x : I.Carrier N) := (⟨g x,bound x⟩ : {a : GeneratedArray // GeneratedStrictDescent a (Item1Reduction.Oracle.seedMatrix (V+3))})
  have noLoop (a : GeneratedArray) (bad : GeneratedStrictDescent a a) : False := by
    induction a using wo.wellFounded.induction with | h a ih => exact ih a bad bad
  refine ⟨f,?_,?_⟩
  · intro x y eq
    have same : g x = g y := congrArg Subtype.val eq
    rcases total x y with xy | xy | yx
    · exact xy
    · exact False.elim (noLoop _ (same ▸ mono xy))
    · exact False.elim (noLoop _ (same.symm ▸ mono yx))
  · intro x y
    refine ⟨fun h => mono h,fun forward => ?_⟩
    rcases total x y with rfl | xy | yx
    · exact False.elim (noLoop _ forward)
    · exact xy
    · exact False.elim (noLoop _ (wo.transitive forward (mono yx)))

end Item1IntrinsicSourceRanking
