import Z2BM4.Source.IntrinsicStoredValue

namespace Item1IntrinsicSourceTree

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Closure)

open Item1IntrinsicDescriptor (Code Tag signature)

open Item1IntrinsicDeclarationHistory (Recipe renameFamily)

open Item1IntrinsicCopyNames (Renaming)

open Item1IntrinsicStoredValue (Value)

variable {I : Structure sig} {V d : Nat} {Γ : List (Tag I)}

open Item1IntrinsicQuantified (N S)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicTokenOrigin (External)

open YesMetaZFC.BMS

abbrev Comparison (I : Structure sig) := I.Carrier N → I.Carrier N → Prop

abbrev Permission (I : Structure sig) := I.Carrier S → Option (Comparison I) → Prop

abbrev Silent : Permission I := fun _ _ => False

def Permits (P : I.Carrier S) (R : Comparison I) : Permission I :=
  fun Y query => Y = P ∧ ∀ T, query = some T → T = R

theorem Permits.copy (src : NameSource I) {a : ValidArray} (c : ExpansionContext a)
    {P : I.Carrier S} (away : External src P) {R : Comparison I} :
    ∀ Y query, Permits P R Y query → Permits P R ((Item1IntrinsicCopyNames.copyNames src c).setName Y) query := by
  rintro Y query ⟨rfl,h⟩
  exact ⟨Item1IntrinsicCopyNames.copyNames_outside src c _ away,h⟩

def SourcedWith (ok : Permission I) : {Γ : List (Tag I)} → {d : Nat} → Code I V Γ d → Prop
  | _,_,.call .. | _,_,.unpack .. => True
  | _,_,.alloc _ _ _ _ body next => (∀ p, SourcedWith ok (body p)) ∧ SourcedWith ok next
  | _,_,.allocBatch _ _ _ body after => (∀ i p, SourcedWith ok (body i p)) ∧ SourcedWith ok after
  | _,_,.fresh r D _ next => (∃ s : Recipe I, s.family = ⟨r,D⟩) ∧ ∀ Y, SourcedWith ok (next Y)
  | _,_,.pack _ _ _ _ next => SourcedWith ok next
  | _,_,.first Y branch => ok Y none ∧ ∀ y, SourcedWith ok (branch y)
  | _,_,@Code.next _ _ _ _ Y R _ _ branch => ok Y (some R) ∧ ∀ y legal, SourcedWith ok (branch y legal)

abbrev Sourced (code : Code I V Γ d) := SourcedWith Silent code

variable {ok ok' : Permission I}

theorem SourcedWith.mono {c : Code I V Γ d} (h : SourcedWith ok c)
    (allow : ∀ Y query, ok Y query → ok' Y query) : SourcedWith ok' c := by
  induction c with
  | call | unpack => trivial
  | alloc _ _ _ _ _ _ ih after => exact ⟨fun p => ih p (h.1 p),after h.2⟩
  | allocBatch _ _ _ _ _ ih after => exact ⟨fun i p => ih i p (h.1 i p),after h.2⟩
  | fresh _ _ _ _ ih => exact ⟨h.1,fun Y => ih Y (h.2 Y)⟩
  | pack _ _ _ _ _ ih => exact ih h
  | first _ _ ih => exact ⟨allow _ _ h.1,fun y => ih y (h.2 y)⟩
  | next _ _ _ _ ih => exact ⟨allow _ _ h.1,fun y legal => ih y legal (h.2 y legal)⟩

theorem Sourced.inAny {c : Code I V Γ d} (h : Sourced c) (ok : Permission I) : SourcedWith ok c :=
  h.mono (fun _ _ impossible => False.elim impossible)

private theorem moved {A B : List (Tag I)} (e : A=B) {c : Code I V A d}
    {u : Code I V B d} (same : HEq u c) (h : SourcedWith ok c) : SourcedWith ok u := by
  cases e
  cases eq_of_heq same
  exact h

theorem SourcedWith.rename (σ : Renaming I) {c : Code I V Γ d} (h : SourcedWith ok c)
    (transport : ∀ Y query, ok Y query → ok' (σ.setName Y) query) : SourcedWith ok' (σ.code c) := by
  induction c with
  | call | unpack => trivial
  | first Y branch ih => exact ⟨transport _ _ h.1,fun y => ih y (h.2 y)⟩
  | next R x token branch ih => exact ⟨transport _ _ h.1,fun y legal => ih y legal (h.2 y legal)⟩
  | pack _ _ _ _ _ after => exact after h
  | @alloc Γ Δ t d e grade fits ord refs body next ih after =>
    refine ⟨fun p => ?_,after h.2⟩
    apply moved (c := σ.code (body (σ.inParam t p))) (by rw [List.map_append,σ.inArgs])
    · apply cast_heq
    · exact ih (σ.inParam t p) (h.1 _)
  | @allocBatch Γ Δ d g n grade spec layout body next ih after =>
    refine ⟨fun i p => ?_,after h.2⟩
    apply moved (c := σ.code (body i (σ.inParam (spec i).target p))) (by
      erw [List.map_append,σ.inArgs (spec i).target p]; rfl)
    · exact HEq.trans (cast_heq ..) (cast_heq ..)
    · exact ih i (σ.inParam (spec i).target p) (h.1 _ _)
  | fresh r D fits next ih =>
    obtain ⟨⟨s,same⟩,after⟩ := h
    refine ⟨⟨s.rename σ,(s.family_rename σ).trans (congrArg (renameFamily σ) same)⟩,fun Y => ?_⟩
    apply moved (c := σ.code (next (σ.undo Y))) (by
      change Tag.marker (σ.setName (σ.undo Y)) _ _ :: _ = _
      rw [σ.nameUndo])
    · apply cast_heq
    · exact ih (σ.undo Y) (after _)

inductive SourcedValueWith (ok : Permission I) : {a : Tag I} → Value I V a → Prop where
  | record {a col addr caps} {kids : ∀ {b}, Var caps b → Value I V b} {grade body funded}
      (code : ∀ p, SourcedWith ok (body p).2)
      (children : ∀ {b} (x : Var caps b), SourcedValueWith ok (kids x)) :
      SourcedValueWith ok (.record (t := a) col addr caps kids grade body funded)

theorem SourcedValueWith.body {a} {v : Value I V a} (h : SourcedValueWith ok v) (p) : SourcedWith ok (v.body p).2 := by
  cases h with | record code _ => exact code _

theorem SourcedValueWith.child {a} {v : Value I V a} (h : SourcedValueWith ok v) {b} (x : Var v.caps b) :
    SourcedValueWith ok (v.child x) := by cases h with | record _ children => exact children _

abbrev EnvSourcedWith (ok : Permission I) {src table w ep} (env : Item1IntrinsicStoredValue.Env (V := V) src table w ep Γ) :=
  ∀ {a} (x : Var Γ a), SourcedValueWith ok (env x).value

private theorem sourcedRecord (σ : Renaming I) {Δ t} (slot : Closure (signature I V) Δ t)
    (code : ∀ p, SourcedWith ok (slot.body p).2)
    (transport : ∀ Y query, ok Y query → ok' (σ.setName Y) query) (p) : SourcedWith ok' (((σ.record slot).body p).2) := by
  let old := (slot.body (σ.inParam t p)).2
  apply moved (c := σ.code old) (by
    erw [List.map_append,σ.inArgs t p]; rfl)
  · exact HEq.trans (cast_heq ..) (cast_heq ..)
  · exact (code _).rename σ transport

/-- Renaming a complete stored record changes all future actual programs
and all captured records by the same map. Their source recipes follow it. -/
theorem SourcedValueWith.rename {a} {v : Value I V a} (h : SourcedValueWith ok v) (σ : Renaming I) (move : Nat → Nat)
    (transport : ∀ Y query, ok Y query → ok' (σ.setName Y) query) : SourcedValueWith ok' (v.rename σ move) := by
  induction h with
  | @record a col addr caps kids grade body funded code _ ih =>
    let recd := Value.record (t := a) col addr caps kids grade body funded
    let shell : Closure (signature I V) caps a := ⟨caps,.id _,grade,body⟩
    apply SourcedValueWith.record (sourcedRecord σ shell code transport)
    intro b x
    obtain ⟨a',j,same,idx⟩ := σ.preimage x
    subst b
    obtain rfl : σ.var j=x := Item1IntrinsicCopyNames.Renaming.varEq idx
    change SourcedValueWith ok' ((recd.rename σ move).child (recd.rename_caps σ move ▸ σ.var j))
    exact (Value.rename_child σ move recd j).symm ▸ ih j

end Item1IntrinsicSourceTree
