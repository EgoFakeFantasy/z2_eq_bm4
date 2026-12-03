import Z2BM4.Source.IntrinsicStoredFuel

namespace Item1IntrinsicFundedAllocation

open YesMetaZFC.BMS YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicGeometry (World)

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicDescriptor (Tag row args Param Code Ordinary)

open Item1IntrinsicQuantified (N)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicDeclarationHistory (Directory)

open Item1IntrinsicFuelAllocation (Reserve Fork)

open Item1IntrinsicStoredFuel (EnvFunded Funded)

open Item1IntrinsicStoredAllocation (SourceAt)

variable {I : Structure sig} {V H d n : Nat} {src : NameSource I} {table : Directory I}
  {w : World} {Γ : List (Tag I)} {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ}

theorem forkEnv {floor} (b : Fork env H d n floor) (paid : EnvFunded H env) :
    EnvFunded H b.nextEnv := by
  intro a x
  rw [b.values x]
  exact (paid x).prefix (env x).valid (isAncestor_lt (env x).edge)
    (fun hi link => Item1IntrinsicRepresentatives.preservedEdge b.parents hi link)

private theorem kept (b : Reserve env H d (n+1)) {r} (low : r<H) (addr : Nat)
    (paid : EnvFunded H env) {a} (x : Var Γ a) :
    Funded ((b.head low).site.install addr) H (env x).value :=
  (paid x).prefix (env x).valid (isAncestor_lt (env x).edge) (fun hi link =>
    ((b.head low).site.installEdges addr (Nat.le_of_lt hi) _).trans link)

private theorem extend {t : Tag I} {w' : World} {tab : Directory I}
    (next : Item1IntrinsicStoredValue.Env (V := V) src tab w' w'.active (t::Γ))
    (head : Funded w' H (next Var.newest).value)
    (tail : ∀ {a} (x : Var Γ a), Funded w' H (next x.weaken).value) : EnvFunded H next := by
  rintro a ⟨(_|j),tag⟩
  · cases tag; exact head
  · exact tail ⟨j,tag⟩

theorem ordinary (b : Reserve env H d (n+1)) {t : Tag I} {caps : List (Tag I)} {e : Nat}
    (low : row t < H) (kind : Ordinary t) (refs : Vars Γ caps)
    (body : (p : Param t) → Code I V (args t p ++ caps) e) (addr : Nat)
    (eFits : e ≤ d) (paid : EnvFunded H env) :
    let out := Item1IntrinsicStoredAllocation.ordinary env kind refs body (b.head low) addr
    EnvFunded H out.env := by
  apply extend
  · exact .record low (b.paid low addr eFits (Nat.le_refl d)).1
      (fun x => kept b low addr paid (refs.get x))
  · exact fun x => kept b low addr paid x

theorem pack (b : Reserve env H d (n+1)) {Y r D} (i : I.Carrier N)
    (m : Var Γ (.marker Y r D)) (v : Var Γ (.base ⟨r,D i⟩)) (low : 0<H) (addr : Nat)
    (paid : EnvFunded H env) :
    let out := Item1IntrinsicStoredAllocation.pack env i m v (b.head low) addr
    EnvFunded H out.env := by
  apply extend
  · apply Funded.record low (b.paid low addr (Nat.zero_le d) (Nat.le_refl d)).1
    rintro a ⟨(_|(_|j)),tag⟩
    · cases tag; exact kept b low addr paid m
    · cases tag; exact kept b low addr paid v
    · exact nomatch tag
  · exact fun x => kept b low addr paid x

theorem fresh (b : Reserve env H d (n+1)) {r D} (low : r+2 < H)
    (info : SourceAt src table (b.mark 0) r D) (addr : Nat) (paid : EnvFunded H env) :
    let out := Item1IntrinsicStoredAllocation.fresh env (b.head low) info addr
    EnvFunded H out.env := by
  apply extend
  · apply Funded.record low (b.paid low addr (Nat.zero_le d) (Nat.le_refl d)).1
    rintro a ⟨j,tag⟩
    cases j <;> contradiction
  · exact fun x => kept b low addr paid x

end Item1IntrinsicFundedAllocation
