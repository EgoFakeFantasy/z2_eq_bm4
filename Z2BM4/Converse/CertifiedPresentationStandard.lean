import Z2BM4.Converse.CertifiedPresentation
import Z2BM4.Converse.StandardCertificateTrace

/-! In the full model the arithmetic path formula reads the ordinary strict
transitive closure. This fact uses only the standard finite beta coding. -/
namespace Z2BM4.CertifiedPresentation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open StandardCertificateTrace (betaEntry below_iff)

private theorem transGen_iff (E : Nat → Nat → Prop) (y x : Nat) :
    Relation.TransGen E y x ↔ ∃ n : Nat, 0<n ∧ ∃ f : Nat → Nat, f 0=y ∧ f n=x ∧
      ∀ i<n, E (f i) (f (i+1)) := by
  constructor
  · intro p
    induction p with
    | @single x step => exact ⟨1,by omega,fun i => if i=0 then y else x,by simp,by simp,by
        intro i hi
        obtain rfl : i=0 := by omega
        simpa using step⟩
    | @tail a x prior edge ih =>
      obtain ⟨n,hn,f,start,finish,run⟩ := ih
      let g (i : Nat) := if i≤n then f i else x
      refine ⟨n+1,by omega,g,by simpa [g,finish] using start,by simp [g],?_⟩
      intro i hi
      by_cases eq : i=n
      · subst i; simpa [g,finish,Nat.not_succ_le_self] using edge
      · have li : i<n := by omega
        simpa only [g,if_pos (Nat.le_of_lt li),if_pos (show i+1≤n by omega)] using run i li
  · rintro ⟨n,hn,f,start,finish,run⟩
    rw [← finish,← start]
    have build : ∀ k, 0<k → k≤n → Relation.TransGen E (f 0) (f k) := by
      intro k
      induction k with
      | zero => omega
      | succ k ih =>
        intro _ hk
        by_cases z : k=0
        · subst k; exact .single (run 0 (by omega))
        · exact .tail (ih (by omega) (by omega)) (run k (by omega))
    exact build _ hn le_rfl

theorem path_standard (E : Nat → Nat → Prop) (y x : Nat) :
    DiagramRanking.Path (M := fullModel) E y x ↔ Relation.TransGen E y x := by
  unfold DiagramRanking.Path
  simp only [betaEntry,below_iff]
  change (∃ n w : Nat, n ≠ 0 ∧ (∀ i a b, w.beta i = a → w.beta i = b → a = b) ∧
      w.beta 0 = y ∧ w.beta n = x ∧
      ∀ i, i<n → ∃ a b, w.beta i=a ∧ w.beta (i+1)=b ∧ E a b) ↔ _
  rw [transGen_iff]
  constructor
  · rintro ⟨n,w,hn,_,start,finish,edges⟩
    exact ⟨n,by omega,Nat.beta w,start,finish,fun i hi => by
      obtain ⟨_,_,rfl,rfl,edge⟩ := edges i hi
      exact edge⟩
  · rintro ⟨n,pos,f,start,finish,edges⟩
    let w := StandardCertificateTrace.vector (fun i : Fin (n+1) => f i)
    have atIndex (i : Nat) (hi : i≤n) : w.beta i = f i :=
      (betaEntry _ _ _).mp ((StandardCertificateTrace.vectorEntry _ (⟨i,by omega⟩ : Fin (n+1)) _).mpr rfl)
    exact ⟨n,w,by omega,fun _ _ _ h k => h.symm.trans k,(atIndex 0 (by omega)).trans start,
      (atIndex n le_rfl).trans finish,fun i hi => ⟨_,_,atIndex i (by omega),atIndex (i+1) (by omega),edges i hi⟩⟩

theorem comparison_standard (active : Unary) (step : Binary) (y x : Nat) :
    Rel (M := fullModel) (comparison active step) y x ↔
      (¬Holds (M := fullModel) active y ∧ ¬Holds (M := fullModel) active x ∧ y<x) ∨
      (¬Holds (M := fullModel) active y ∧ Holds (M := fullModel) active x) ∨
      (Holds (M := fullModel) active y ∧ Holds (M := fullModel) active x ∧
        Relation.TransGen (Rel (M := fullModel) step) y x) := by
  rw [comparison_read,below_iff,path_standard]

end Z2BM4.CertifiedPresentation
