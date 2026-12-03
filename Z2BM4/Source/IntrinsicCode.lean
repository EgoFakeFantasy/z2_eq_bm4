namespace Item1IntrinsicCode

universe u

structure Var {T : Type u} (Γ : List T) (A : T) where
  index : Nat
  slot : Γ[index]? = some A

inductive Vars {T : Type u} (Γ : List T) : List T → Type u where
  | nil : Vars Γ []
  | cons {A Δ} : Var Γ A → Vars Γ Δ → Vars Γ (A :: Δ)

namespace Var

def newest {T : Type u} {Γ : List T} {A : T} : Var (A::Γ) A := ⟨0,rfl⟩

def weaken {T : Type u} {Γ : List T} {A B : T} (x : Var Γ A) : Var (B::Γ) A := ⟨x.index+1,x.slot⟩

end Var

namespace Vars

variable {T : Type u} {Γ Δ Θ : List T}

def map (f : ∀ {A}, Var Γ A → Var Δ A) : {Θ : List T} → Vars Γ Θ → Vars Δ Θ
  | _, .nil => .nil
  | _, .cons x xs => .cons (f x) (map f xs)

def weaken {B : T} (xs : Vars Γ Θ) : Vars (B::Γ) Θ := xs.map (fun x => x.weaken)

def id : (Γ : List T) → Vars Γ Γ
  | [] => .nil
  | _::Γ => .cons .newest (id Γ).weaken

def get : {Δ : List T} → Vars Γ Δ → {A : T} → Var Δ A → Var Γ A
  | [], .nil, _, ⟨i,h⟩ => by simp at h
  | _::_, .cons x _, _, ⟨0,h⟩ => by cases h; exact x
  | _::_, .cons _ xs, _, ⟨i+1,h⟩ => get xs ⟨i,h⟩

def bind (env : Vars Γ Δ) (xs : Vars Δ Θ) : Vars Γ Θ := xs.map env.get

end Vars

/-- An interface specifies even the argument context of a specialized call.
A label names a block checked under the indicated formal slots. -/
structure Signature where
  Ty : Type
  row : Ty → Nat
  Param : Ty → Type
  args : (t : Ty) → Param t → List Ty
  Label : List Ty → Type

structure Closure (s : Signature) (heap : List s.Ty) (t : s.Ty) where
  captured : List s.Ty
  slots : Vars heap captured
  grade : Nat
  body : (p : s.Param t) → s.Label (s.args t p ++ captured)

end Item1IntrinsicCode
