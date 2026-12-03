import Z2BM4.Source.GradedEquality
import Z2BM4.Source.Foundation.Logic.FirstOrder.FreshVariable

namespace Item1SetTransport

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder

open Item1GradedEquality

variable {σ : Signature.{0,0,0}} {N S : σ.SortSymbol} (L : Item1Extensionality.Language σ N S)

variable {B F G : SortContext σ}

theorem weakPoint (a b : OpenTerm σ G S) (s : σ.SortSymbol) :
    (pointEq L a b).weakenFree s = pointEq L (a.weakenFree s) (b.weakenFree s) := by
  classical
  have p := translateSub L (.equal a b) (Substitution.free_map
    (VariableSubstitution.of_renaming (VariableRenaming.weaken s)))
  simp [translate,Substitution.free_map,Formula.substitute,Formula.substituteMapped] at p
  simpa only [Formula.weakenFree_eq_renameMapped,Term.weakenFree,Term.rename,Renaming.weakenFree,Renaming.free] using p.symm

structure Assignment (σ : Signature) (B F G : SortContext σ) where
  bound : VariableSubstitution σ B [] G
  free : VariableSubstitution σ F [] G

def Assignment.lift (q : Assignment σ B F G) (s : σ.SortSymbol) : Assignment σ (s::B) F (s::G) :=
  ⟨fun x => Term.openBoundTop s (VariableSubstitution.liftBound s q.bound x),
   fun x => Term.openBoundTop s ((q.free x).weakenBound s)⟩

/-- Opening after substitution agrees with extending the assignment first. -/
theorem opened (q : Assignment σ B F G) (s : σ.SortSymbol) (a : Formula σ (s::B) F) :
    Formula.openBoundTop s (a.substituteMapped (VariableSubstitution.liftBound s q.bound)
      (VariableSubstitution.weakenBound s q.free)) =
      a.substituteMapped (q.lift s).bound (q.lift s).free := by
  unfold Formula.openBoundTop
  rw [Formula.substituteMapped_comp]
  rfl

def NoSetEquality : {B F : SortContext σ} → Formula σ B F → Prop
  | _,_,@Formula.equal _ _ _ s _ _ => s ≠ S
  | _,_,.neg a => NoSetEquality a
  | _,_,.forallE _ a | _,_,.existsE _ a => NoSetEquality a
  | _,_,.imp a b | _,_,.iff a b | _,_,.conj a b | _,_,.disj a b =>
    NoSetEquality a ∧ NoSetEquality b
  | _,_,_ => True

theorem cleared [DecidableEq σ.SortSymbol] (a : Formula σ B F) :
    NoSetEquality (S := S) (translate L a) := by
  induction a with
  | @equal B F s t u =>
    by_cases e : s = S
    · subst s
      simp [translate,pointEq,Item1Comprehension.Membership.atom,NoSetEquality]
    · simp [translate,e,NoSetEquality]
  | neg a h | forallE _ a h | existsE _ a h => exact h
  | imp a b h k | iff a b h k | conj a b h k | disj a b h k => exact ⟨h,k⟩
  | _ => trivial

end Item1SetTransport
