import Z2BM4.Source.IntrinsicFueledExecution
import Z2BM4.Source.IntrinsicSourceTree

namespace Item1IntrinsicFueledReply

open YesMetaZFC.BMS StabilityFrame YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Code)

open Item1IntrinsicQuantified (N S)

open Item1IntrinsicDescriptorHeap (NameSource Token)

open Item1IntrinsicGeometry (World)

open Item1IntrinsicTokenOrigin (External)

open Item1IntrinsicStoredAllocation (receipt)

open Item1IntrinsicFuelAllocation (Chain)

open Item1IntrinsicStoredFuel (Funded EnvFunded)

open Item1IntrinsicStoredValue (Value)

open Item1IntrinsicFueledExecution (Entry)

open Item1IntrinsicSourceTree (Permission SourcedValueWith EnvSourcedWith)

variable {I : Structure sig} {V H : Nat} {src : NameSource I} {Y : I.Carrier S}

/-- This frame, its fresh address and its entire remaining chain precede
the numerical choice. Only the type of its new receipt depends on the reply. -/
structure Frame (q : Entry src V H) (Y : I.Carrier S) where
  world : World
  binder : Nat
  down : GeneratedStrictDescent world.matrix q.state.world.matrix
  beyond : q.state.world.active ≤ world.active
  remaining : Chain world H world.active (q.state.fuel-1)
  env : (y : I.Carrier N) → Item1IntrinsicStoredValue.Env (V := V) src q.state.table world world.active (Token y Y :: q.state.context)
  funded : ∀ y, EnvFunded H (env y)
  newSlot : ∀ y, let v := (env y Var.newest).value
    v.col=binder ∧ v.address=q.state.nextAddress ∧ v.caps=[] ∧ v.grade=0
  prior : ∀ y {a} (x : Var q.state.context a), (env y x.weaken).value = (q.state.env x).value

noncomputable def prepare (wf : WellFounded GeneratedStrictDescent) (wide : V < H)
    (q : Entry src V H) (Y : I.Carrier S) (authorized : External src Y) (positive : 0 < q.state.fuel) :
    Frame q Y := by
  let b := Item1IntrinsicFueledDispatch.prepareOne wf q.state q.placed.chain wide q.placed.rows positive 0
  have low : 0 < H := by omega
  let ready := b.reserve.head low
  let addr := q.state.nextAddress
  let w' := ready.site.install addr
  let allocation (y : I.Carrier N) := receipt b.nextEnv authorized y ready addr
  have paid : EnvFunded H b.nextEnv := Item1IntrinsicFundedAllocation.forkEnv b q.placed.heap
  let bank := b.reserve.paid low addr (e := 0) (Nat.zero_le _) (Nat.le_refl _)
  refine ⟨w',ready.site.binder,(Relation.TransGen.single (ready.site.step addr)).trans b.down,b.beyond,bank.2,
    fun y => (allocation y).env,?_,fun _ => ⟨rfl,rfl,rfl,rfl⟩,fun y _ x => b.values x⟩
  intro y a x
  rcases x with ⟨(_|i),tag⟩
  · cases tag
    apply Funded.record low bank.1
    rintro _ ⟨j,h⟩; cases j <;> contradiction
  · let old : Var q.state.context a := ⟨i,tag⟩
    let v := b.nextEnv old
    exact (paid old).prefix v.valid (isAncestor_lt v.edge)
      (fun hi e => (ready.site.installEdges addr (Nat.le_of_lt hi) _).trans e)

variable {q : Entry src V H}

/-- Enter the selected branch at exactly its common source grade. -/
def Frame.enter (f : Frame q Y) (y : I.Carrier N) {d}
    (branch : Code I V (Token y Y :: q.state.context) d) (fits : d+1 ≤ q.state.fuel) :
    Entry src V H :=
  ⟨⟨f.world,q.state.table,.retain q.state.history,_,⟨d,branch⟩,f.env y,d,Nat.le_refl _,q.state.nextAddress+1⟩,
    f.remaining.take (show d ≤ q.state.fuel-1 by omega),f.funded y⟩

/-- Any hereditary property passes through an external reply when it holds
of records with no captured values and an impossible call parameter. -/
theorem Frame.carry (f : Frame q Y) (y : I.Carrier N)
    (property : ∀ {a}, Value I V a → Prop)
    (head : ∀ (v : Value I V (Token y Y)), v.caps=[] → property v)
    (prior : ∀ {a} (x : Var q.state.context a), property (q.state.env x).value) :
    ∀ {a} (x : Var (Token y Y::q.state.context) a), property (f.env y x).value := by
  rintro a ⟨(_|i),tag⟩
  · cases tag; exact head _ (f.newSlot y).2.2.1
  · let x : Var q.state.context a := ⟨i,tag⟩
    exact (f.prior y x).symm ▸ prior x

theorem Frame.sourcedWith {ok : Permission I} (f : Frame q Y) (y : I.Carrier N)
    (old : EnvSourcedWith ok q.state.env) : EnvSourcedWith ok (f.env y) := by
  intro a x
  apply f.carry y (fun {_} v => SourcedValueWith ok v) _ (@old) x
  rintro ⟨col,addr,caps,kids,grade,body,paid⟩ empty
  cases empty
  apply SourcedValueWith.record (a := Token y Y) (fun p => (show Empty from p).elim)
  rintro _ ⟨i,h⟩; cases i <;> contradiction

end Item1IntrinsicFueledReply
