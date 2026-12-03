import Z2BM4.Source.IntrinsicFundedAllocation

namespace Item1IntrinsicFundedBatch

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicGeometry (World)

open Item1IntrinsicDescriptor (Tag)

open Item1IntrinsicDescriptorHeap (NameSource)

open Item1IntrinsicDeclarationHistory (Directory)

open Item1IntrinsicStoredFuel (EnvFunded)

open Item1IntrinsicFuelAllocation (Batch BatchRun)

variable {I : Structure sig} {V H d n : Nat} {src : NameSource I} {table : Directory I} {w w' : World} {Γ Δ : List (Tag I)}

theorem paid {s : Batch I V H d Γ Δ n} {addr : Nat}
    {env : Item1IntrinsicStoredValue.Env (V := V) src table w w.active Γ}
    {exit : Item1IntrinsicStoredValue.Env (V := V) src table w' w'.active Δ}
    (ran : BatchRun H d s (@env) addr (@exit)) (input : EnvFunded H env) : EnvFunded H exit := by
  induction ran with
  | done => exact input
  | @alloc _ _ _ _ _ _ kind refs body low grade _ _ _ b addr _ _ _ ih =>
    exact ih (Item1IntrinsicFundedAllocation.ordinary b low kind refs body addr grade input)

end Item1IntrinsicFundedBatch
