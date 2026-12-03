import Z2BM4.Source.IntrinsicLinkedExecution

namespace Item1IntrinsicReceiptHistory

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified (N S kont)

open Item1IntrinsicDescriptor (Tag row Code args Param)

open Item1IntrinsicDescriptorHeap (NameSource Token)

open Item1IntrinsicStoredValue (Value Ref)

open Item1IntrinsicCopyNames (Renaming)

open Item1IntrinsicTokenOrigin (External)

open Item1IntrinsicStoredTransfers (State appendEnv)

open Item1IntrinsicFueledExecution (Entry)

open Item1IntrinsicFueledDispatch (prepareOne dispatch Source)

open Item1IntrinsicFuelAllocation (Fork)

variable {I : Structure sig} {V H : Nat} {src : NameSource I} {P : I.Carrier S} {history future : List (I.Carrier N)}

inductive Seen (P : I.Carrier S) (history : List (I.Carrier N)) : {a : Tag I} → Value I V a → Prop where
  | record {a col addr caps} {kids : ∀ {b}, Var caps b → Value I V b} {grade body funded}
      (seen : ∀ n, a = Token n P → n ∈ history)
      (children : ∀ {b} (x : Var caps b), Seen P history (kids x)) :
      Seen P history (.record (t := a) col addr caps kids grade body funded)

theorem Seen.member {n} {v : Value I V (Token n P)} (covered : Seen P history v) : n ∈ history := by
  cases covered with | record seen _ => exact seen n rfl

theorem Seen.child {a} {v : Value I V a} (covered : Seen P history v) {t} (x : Var v.caps t) :
    Seen P history (v.child x) := by cases covered with | record _ kids => exact kids x

theorem Seen.mono {a} {v : Value I V a} (old : Seen P history v) (more : ∀ n ∈ history, n ∈ future) :
    Seen P future v := by
  induction old with | record check _ ih => exact .record (fun n hit => more n (check n hit)) ih

abbrev EnvSeen (P : I.Carrier S) (history : List (I.Carrier N)) {src table w ep Γ}
    (env : Item1IntrinsicStoredValue.Env (V := V) src table w ep Γ) := ∀ {a} (x : Var Γ a), Seen P history (env x).value

private theorem beforeRename (σ : Renaming I) (fixes : σ.setName P=P) {a} {n}
    (eq : σ.tag a = Token n P) : a = Token n P := by
  cases a with
  | marker => cases eq
  | base t =>
    obtain ⟨r,T⟩ := t
    cases T with
    | mem x Y =>
      have inj {k l : I.Carrier N} {A B : I.Carrier S} (h : Token k A=Token l B) : k=l ∧ A=B := by
        cases h; exact ⟨rfl,rfl⟩
      obtain ⟨rfl,same⟩ := inj eq
      have names : Y=P := (σ.undoName Y).symm.trans ((congrArg σ.undo (same.trans fixes.symm)).trans (σ.undoName P))
      cases names; rfl
    | kont | bot | proc | all | eqv => cases eq

theorem Seen.rename {a} {v : Value I V a} (old : Seen P history v) (σ : Renaming I)
    (move : Nat → Nat) (fixed : σ.setName P=P) : Seen P history (v.rename σ move) := by
  induction old with
  | @record a col addr caps kids grade body paid check _ ih =>
    let recd := Value.record (t := a) col addr caps kids grade body paid
    apply Seen.record (fun n h => check n (beforeRename σ fixed h))
    intro b x
    obtain ⟨a',j,same,idx⟩ := σ.preimage x
    subst b
    obtain rfl : σ.var j=x := Item1IntrinsicCopyNames.Renaming.varEq idx
    change Seen P history ((recd.rename σ move).child (recd.rename_caps σ move ▸ σ.var j))
    exact (Value.rename_child σ move recd j).symm ▸ ih j

private theorem appendSeen {table w ep Γ Δ}
    (l : Item1IntrinsicStoredValue.Env (V := V) src table w ep Γ)
    (r : Item1IntrinsicStoredValue.Env (V := V) src table w ep Δ)
    (left : EnvSeen P history l) (right : EnvSeen P history r) : EnvSeen P history (appendEnv (@l) (@r)) := by
  induction Γ with
  | nil => exact right
  | cons a Γ ih =>
    rintro b ⟨(_|i),h⟩
    · cases h; exact left .newest
    · exact ih (fun x => l x.weaken) (fun x => left x.weaken) ⟨i,h⟩

theorem call (wf : WellFounded GeneratedStrictDescent) (q : State src V) {t}
    (f : Var q.context t) (p : Param t) (xs : Vars q.context (args t p)) (old : EnvSeen P history q.env) :
    EnvSeen P history (Item1IntrinsicStoredTransfers.call wf q f p xs).out.env := by
  apply appendSeen
  · exact fun x => old (xs.get x)
  · exact fun x => (old f).child x

private theorem retype {tab w ep a b} (eq : a=b) (v : Ref (V := V) src tab w ep a) (seen : Seen P history v.value) :
    Seen P history ((eq ▸ v : Ref _ _ _ _ b).value) := by cases eq; exact seen

theorem unpack (wf : WellFounded GeneratedStrictDescent) (q : State src V) {Y r D n} (wide : r+2≤V)
    (m : Var q.context (.marker Y r D)) (t : Var q.context (Token n Y))
    (k : Var q.context (.base (kont ⟨r,D n⟩))) (away : External src P) (old : EnvSeen P history q.env) :
    EnvSeen P history (Item1IntrinsicStoredTransfers.openToken wf q wide m t k).out.env := by
  let token := q.env t
  let key := q.env m
  let fields := Item1IntrinsicStoredLookup.read token key.valid.shape.2 key.valid.shape.1
  have stored : Seen P history fields.payload.value := (old t).child _
  rintro a ⟨(_|(_|i)),tag⟩
  · cases tag; exact old k
  · cases tag; apply retype; exact stored.rename _ _ (Item1IntrinsicCopyNames.copyNames_outside src _ _ away)
  · contradiction

private theorem atFork {q : State src V} {d n floor} (f : Fork q.env H d n floor)
    (old : EnvSeen P history q.env) : EnvSeen P history f.nextEnv := by
  intro a x; rw [f.values x]; exact old x

private theorem consSeen {tab w Γ t}
    (env : Item1IntrinsicStoredValue.Env (V := V) src tab w w.active (t::Γ))
    (head : Seen P history (env Var.newest).value)
    (tail : ∀ {a} (x : Var Γ a), Seen P history (env x.weaken).value) : EnvSeen P history env := by
  rintro a ⟨(_|i),hit⟩
  · cases hit; exact head
  · exact tail ⟨i,hit⟩

private theorem batchRun {g Γ Δ n src table w w' addr}
    {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ}
    {exit : Item1IntrinsicStoredValue.Env (V := V) src table w' w'.active Δ}
    {b : Item1IntrinsicFuelAllocation.Batch I V H g Γ Δ n}
    (ran : Item1IntrinsicFuelAllocation.BatchRun H g b (@env) addr (@exit))
    (old : EnvSeen P history env) : EnvSeen P history exit := by
  induction ran with
  | done => exact old
  | @alloc _ _ _ _ _ _ kind refs _ _ _ _ _ _ _ _ _ _ _ ih =>
    apply ih
    apply consSeen
    · exact Seen.record (fun n hit => by cases hit; exact False.elim kind) (fun x => old (refs.get x))
    · exact fun x => old x

private theorem batch {g n spec Δ} (wf : WellFounded GeneratedStrictDescent) (q : State src V)
    (chain : Item1IntrinsicFuelAllocation.Chain q.world H q.world.active q.fuel) (high : V < H)
    (rows : ∀ {a}, Var q.context a → row a < H) (room : g+1 ≤ q.fuel)
    (layout : Item1IntrinsicDescriptor.Layout I V g n spec q.context Δ)
    (body : Item1IntrinsicSevenBatch.Bodies V spec) (after : Code I V Δ g)
    (old : EnvSeen P history q.env) :
    EnvSeen P history (Item1IntrinsicSevenBatch.step wf q chain high rows room layout body after).out.env := by
  let f := Item1IntrinsicFuelAllocation.fork wf q.env q.history (chain.take room)
    (Nat.zero_lt_of_lt high) rows n 0
  let out := (Item1IntrinsicSevenBatch.toBatch high layout body).execute f.nextEnv f.reserve q.nextAddress
  intro a x
  exact batchRun out.trace (atFork f old) x

/-- A private token cannot be counted as an oracle receipt. Its key gives
the declaration's physical name even if the payload contains old receipts. -/
theorem internal (wf : WellFounded GeneratedStrictDescent) (wide : V<H) (away : External src P)
    (entry : Entry src V H) {d} (c : Code I V entry.state.context d) (issued : entry.state.pc = ⟨d,c⟩)
    (s : Source c) (heap : EnvSeen P history entry.state.env) :
    EnvSeen P history (dispatch wf entry.state entry.placed.chain wide entry.placed.rows c issued s).out.env := by
  let q := entry.state
  have enough := Item1IntrinsicFueledDispatch.paid issued
  cases c with
  | first | next => exact nomatch s
  | call _ f p xs => intro a x; exact call wf q f p xs heap x
  | unpack cap n m t k => intro a x; exact unpack wf q cap m t k away heap x
  | allocBatch grade spec layout body next =>
    intro a x
    exact batch wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) layout body next heap x
  | alloc bound cap kind refs body next =>
    let f := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    have held : EnvSeen P history f.nextEnv := atFork f heap
    apply consSeen
    · apply Seen.record (fun n eq => by cases eq; exact False.elim kind) (fun x => held (refs.get x))
    · exact fun x => held x
  | pack cap n m v next =>
    let f := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega) 0
    have held : EnvSeen P history f.nextEnv := atFork f heap
    apply consSeen
    · apply Seen.record
      · intro x eq
        have cert := (q.env m).valid.shape.1
        have inj {k l : I.Carrier N} {A B : I.Carrier S} (h : Token k A=Token l B) : A=B := by cases h; rfl
        exact False.elim (away _ ((inj eq).symm.trans cert))
      · rintro a ⟨(_|(_|i)),hit⟩
        · cases hit; exact held m
        · cases hit; exact held v
        · exact nomatch hit
    · exact fun x => held x
  | fresh r D cap next =>
    let f := prepareOne wf q entry.placed.chain wide entry.placed.rows (by dsimp [q]; omega)
      (Item1IntrinsicStoredAllocation.sourceWidth q.history s.val.assignment [])
    have held : EnvSeen P history f.nextEnv := atFork f heap
    apply consSeen
    · apply Seen.record (fun _ h => by cases h)
      rintro a ⟨i,h⟩; cases i <;> contradiction
    · exact fun x => held x

theorem reply {q : Entry src V H} {Y} (frame : Item1IntrinsicFueledReply.Frame q Y)
    (y : I.Carrier N) (old : EnvSeen P history q.state.env) : EnvSeen P (y::history) (frame.env y) := by
  intro a x
  apply frame.carry y (fun {_} v => Seen P (y::history) v) _ (fun x => (old x).mono (fun _ h => List.mem_cons_of_mem _ h)) x
  rintro ⟨col,addr,caps,kids,grade,body,funded⟩ empty
  cases empty
  apply Seen.record (a := Token y Y)
  · intro n eq; cases eq; exact List.mem_cons_self
  · rintro b ⟨i,h⟩; cases i <;> contradiction

open Item1IntrinsicLinkedExecution (Linked Answer)

open Item1IntrinsicSourceTree (Permits SourcedWith)

variable {R : I.Carrier N → I.Carrier N → Prop}

def advanceHistory {Γ d} : (c : Code I V Γ d) → Answer c → List (I.Carrier N) → List (I.Carrier N)
  | .first ..,y,h => y::h
  | .next ..,y,h => y.val::h
  | .call ..,_,h | .alloc ..,_,h | .allocBatch ..,_,h | .fresh ..,_,h | .pack ..,_,h | .unpack ..,_,h => h

theorem execute (wf : WellFounded GeneratedStrictDescent) (wide : V<H) (ext : External src P)
    (q : Linked src V H P R) {d} (c : Code I V q.state.context d) (issued : q.state.pc=⟨d,c⟩)
    (known : SourcedWith (Permits P R) c) (old : EnvSeen P history q.state.env) (answer : Answer c) :
    EnvSeen P (advanceHistory c answer history)
      (((Item1IntrinsicLinkedExecution.execute wf wide ext q c issued known).resume answer).state.env) := by
  cases c with
  | call | alloc | allocBatch | pack | unpack =>
    intro a x; exact internal wf wide ext q.toEntry _ issued () old x
  | fresh =>
    intro a x; exact internal wf wide ext q.toEntry _ issued ⟨known.1.choose,known.1.choose_spec⟩ old x
  | first Y branch =>
    have name : Y=P := known.1.1
    have fit := Item1IntrinsicFueledDispatch.paid issued
    let frame := Item1IntrinsicFueledReply.prepare wf wide q.toEntry Y (name ▸ ext) (by omega)
    intro a x; exact reply frame answer old x
  | next T n token branch =>
    rename_i Y
    have name : Y=P := known.1.1
    have fit := Item1IntrinsicFueledDispatch.paid issued
    let frame := Item1IntrinsicFueledReply.prepare wf wide q.toEntry Y (name ▸ ext) (by omega)
    intro a x; exact reply frame answer.val old x

theorem fetch (wf : WellFounded GeneratedStrictDescent) (wide : V<H) (ext : External src P)
    (q : Linked src V H P R) (old : EnvSeen P history q.state.env) (answer : Answer q.state.pc.2) :
    EnvSeen P (advanceHistory q.state.pc.2 answer history)
      (((Item1IntrinsicLinkedExecution.fetch wf wide ext q).resume answer).state.env) :=
  fun x => execute wf wide ext q q.state.pc.2 rfl q.code old answer x

/-- Replay a finite linked execution, recording only numerical answers to
real fetched requests in reverse chronological order. -/
def replies {wf wide ext} {start endState : Linked src V H P R}
    (trace : Item1IntrinsicLinkedExecution.Run wf wide ext start endState) (initial : List (I.Carrier N)) :
    List (I.Carrier N) :=
  match trace with
  | .nil => initial
  | .step (q := q) prior answer => advanceHistory q.state.pc.2 answer (replies prior initial)

theorem afterRun {wf wide ext} {start endState : Linked src V H P R}
    (trace : Item1IntrinsicLinkedExecution.Run wf wide ext start endState)
    (old : EnvSeen P history start.state.env) : EnvSeen P (replies trace history) endState.state.env := by
  induction trace with
  | nil => exact old
  | @step q prior a ih => exact fun x => fetch wf wide ext q ih a x

/-- Read the actual operand of a fetched predecessor request, including one
that runs long after the receipt was captured. The requested predecessor
relation is the linker's relation and its upper endpoint was actually seen. -/
theorem nextAuthorized {wf wide ext} {start last : Linked src V H P R}
    (trace : Item1IntrinsicLinkedExecution.Run wf wide ext start last) (old : EnvSeen P history start.state.env)
    {g Y T n} (t : Var last.state.context (Token n Y))
    (branch : (y : I.Carrier N) → T y n → Code I V (Token y Y :: last.state.context) g)
    (issued : last.state.pc = ⟨g+1,.next T n t branch⟩) :
    Y = P ∧ T = R ∧ n ∈ replies trace history := by
  have ok := last.code
  rw [issued] at ok
  have name : Y=P := ok.1.1
  cases name
  exact ⟨rfl,ok.1.2 _ rfl,(afterRun trace old t).member⟩

end Item1IntrinsicReceiptHistory
