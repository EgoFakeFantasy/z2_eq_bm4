import Z2BM4.Source.IntrinsicCopyNames

namespace Item1IntrinsicCopyNames.Renaming

open YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var)

open Item1IntrinsicDescriptor (Tag)

variable {I : Structure sig} {Δ : List (Tag I)} (σ : Renaming I)

theorem preimage {u} (v : Var (Δ.map σ.tag) u) :
    ∃ (t : Tag I) (x : Var Δ t), σ.tag t = u ∧ x.index = v.index := by
  obtain ⟨i,h⟩ := v
  rw [List.getElem?_map] at h
  cases val : Δ[i]? with
  | none => simp [val] at h
  | some t =>
    simp [val] at h
    exact ⟨t,⟨i,val⟩,h,rfl⟩

theorem varEq {T : Type} {Γ : List T} {t} {x y : Var Γ t} (e : x.index = y.index) : x=y := by
  cases x; cases y; cases e; rfl

end Item1IntrinsicCopyNames.Renaming
