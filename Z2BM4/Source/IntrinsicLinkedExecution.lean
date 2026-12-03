import Z2BM4.Source.IntrinsicFueledReply
import Z2BM4.Source.IntrinsicLinkedInternal

namespace Item1IntrinsicLinkedExecution

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicQuantified (N S)

open Item1IntrinsicDescriptor (Code)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicSourceTree (Permits SourcedWith EnvSourcedWith)

open Item1IntrinsicTokenOrigin (External)

open Item1IntrinsicFueledDispatch (Source dispatch)

open Item1IntrinsicFueledExecution (Entry)

open Item1IntrinsicGeometry (World)

variable {I : Structure sig} {src : NameSource I} {V H : Nat} {P : I.Carrier S} {R : I.Carrier N → I.Carrier N → Prop}

structure Linked (src : NameSource I) (V H : Nat) (P : I.Carrier S) (R : I.Carrier N → I.Carrier N → Prop)
    extends Entry src V H where
  code : SourcedWith (Permits P R) state.pc.2
  records : EnvSourcedWith (Permits P R) state.env

def Answer {Γ d} : Code I V Γ d → Type
  | .first .. => I.Carrier N
  | .next R x .. => {y : I.Carrier N // R y x}
  | .allocBatch .. | .alloc .. | .call .. | .fresh .. | .pack .. | .unpack .. => Unit

structure Successors (q : Linked src V H P R) (A : Type) where
  world : World
  down : GeneratedStrictDescent world.matrix q.state.world.matrix
  resume : A → Linked src V H P R
  shared : ∀ a, (resume a).state.world = world
  active : ∀ a, q.state.world.active ≤ (resume a).state.world.active
  retained : ∀ a {i s}, i < q.state.world.active → q.state.table i = some s →
    (resume a).state.table i = some s

private noncomputable def internal (wf : WellFounded GeneratedStrictDescent) (wide : V < H)
    (ext : External src P) (q : Linked src V H P R) {d} (c : Code I V q.state.context d)
    (issued : q.state.pc = ⟨d,c⟩) (s : Source c) (known : SourcedWith (Permits P R) c) :
    Successors q (Answer c) :=
  let move := dispatch wf q.state q.placed.chain wide q.placed.rows c issued s
  let paid := Item1IntrinsicFueledExecution.preserve wf q.state q.placed wide c issued s
  let source := Item1IntrinsicLinkedInternal.preserve wf wide P ext R q.toEntry c issued s known q.records
  ⟨move.out.world,move.down,fun _ => ⟨⟨move.out,paid⟩,source.1,source.2⟩,fun _ => rfl,
   fun _ => move.active,fun _ {_ _} inside old => move.retains inside old⟩

noncomputable def execute (wf : WellFounded GeneratedStrictDescent) (wide : V < H)
    (ext : External src P) (q : Linked src V H P R) {d} (c : Code I V q.state.context d)
    (issued : q.state.pc = ⟨d,c⟩) (known : SourcedWith (Permits P R) c) : Successors q (Answer c) := by
  have fit := Item1IntrinsicFueledDispatch.paid issued
  cases c with
  | call | alloc | allocBatch | pack | unpack => exact internal wf wide ext q _ issued () known
  | fresh =>
    exact internal wf wide ext q _ issued ⟨known.1.choose,known.1.choose_spec⟩ known
  | first Y branch =>
    have name : Y=P := known.1.1
    let frame := Item1IntrinsicFueledReply.prepare wf wide q.toEntry Y (name ▸ ext) (by omega)
    exact ⟨frame.world,frame.down,fun y =>
      ⟨frame.enter y (branch y) fit,known.2 y,frame.sourcedWith y q.records⟩,
      fun _ => rfl,fun _ => frame.beyond,fun _ {_ _} _ old => old⟩
  | next R' x m branch =>
    rename_i Y
    have name : Y=P := known.1.1
    let frame := Item1IntrinsicFueledReply.prepare wf wide q.toEntry Y (name ▸ ext) (by omega)
    exact ⟨frame.world,frame.down,fun y =>
      ⟨frame.enter y.val (branch y.val y.property) fit,known.2 y.val y.property,frame.sourcedWith y.val q.records⟩,
      fun _ => rfl,fun _ => frame.beyond,fun _ {_ _} _ old => old⟩

noncomputable def fetch (wf : WellFounded GeneratedStrictDescent) (wide : V < H)
    (ext : External src P) (q : Linked src V H P R) : Successors q (Answer q.state.pc.2) :=
  execute wf wide ext q q.state.pc.2 rfl q.code

inductive Run (wf : WellFounded GeneratedStrictDescent) (wide : V < H) (ext : External src P)
    (start : Linked src V H P R) : Linked src V H P R → Type where
  | nil : Run wf wide ext start start
  | step {q} (prior : Run wf wide ext start q) (a : Answer q.state.pc.2) :
      Run wf wide ext start ((fetch wf wide ext q).resume a)

/-- The same seed initializes any closed source-authorized command, before
the first reply and independently of the initial local fuel. -/
def start (src : NameSource I) (V d : Nat) (code : Code I V [] d) (allowed : SourcedWith (Permits P R) code) :
    Linked src V (V+1) P R :=
  ⟨Item1IntrinsicFueledExecution.start src V d code,allowed,fun ⟨i,h⟩ => by cases i <;> contradiction⟩

end Item1IntrinsicLinkedExecution
