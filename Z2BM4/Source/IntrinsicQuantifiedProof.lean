import Z2BM4.Source.IntrinsicPropositional
import Z2BM4.Source.IntrinsicRegular

namespace Item1IntrinsicQuantifiedProof

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge

open Item1IntrinsicCode (Var Vars)

open Item1IntrinsicQuantified

open Item1OpenCommandSyntax (Cmd)

variable {F G : SortContext sig} {I : Structure sig}

private def atom {B} (η : Env I [] F) (a : Formula sig B F) : Tag I := by
  cases B with
  | nil => exact read a η
  | cons => exact bot

private def image (η : Env I [] F) : Item1IntrinsicPropositional.Ty F → Tag I
  | .atom a => atom η a
  | .bot => bot
  | .kont a => kont (image η a)
  | .proc a b => proc (image η a) (image η b)

private def nominalRow : Item1IntrinsicPropositional.Ty F → Nat
  | .atom (B := []) a => rank a
  | .atom (B := _::_) _ | .bot => 0
  | .kont a => nominalRow a + 1
  | .proc a b => arrowRow (nominalRow a) (nominalRow b)

private theorem imageRow (η : Env I [] F) (t : Item1IntrinsicPropositional.Ty F) :
    (image η t).1 = nominalRow t := by
  induction t with
  | bot => rfl
  | atom a => rename_i B; cases B <;> rfl
  | kont a ih => exact congrArg (·+1) ih
  | proc a b left right => simp only [image,proc,nominalRow,left,right]

private theorem binary {T : Type} (f : T → T → T) {a b c d} (h : a = b) (k : c = d) :
    f a c = f b d := by cases h; cases k; rfl

private theorem atFormula (η : Env I [] F) : (a : OpenFormula sig F) →
    image η (Item1IntrinsicPropositional.value a) = read a η
  | .falsum | .truth | .rel .. | .equal .. | .forallE .. | .existsE .. => rfl
  | .neg a => congrArg neg (atFormula η a)
  | .imp a b => binary proc (atFormula η a) (atFormula η b)
  | .conj a b => binary pair (atFormula η a) (atFormula η b)
  | .disj a b => binary either (atFormula η a) (atFormula η b)
  | .iff a b => binary iffTy (atFormula η a) (atFormula η b)

private def mapVar {T U : Type} {Γ : List T} {a : T} (g : T → U) (v : Var Γ a) : Var (Γ.map g) (g a) :=
  ⟨v.index,by simp [List.getElem?_map,v.slot]⟩

open Item1IntrinsicPropositional (Checked)

/-- Inspect the types in the existing checked template, even when a
propositional variable is instantiated with an arbitrary quantified formula. -/
private def checkRows {Γ : List (Item1IntrinsicPropositional.Ty F)} {q : Cmd} : Checked Γ q → Nat
  | .absurd .. => 0
  | .jump1 (A := a) .. => nominalRow (.kont a)
  | .jump2 (A := a) (B := b) .. => nominalRow (.proc a b)
  | .save1 (A := a) n b => max (nominalRow (.kont a)) (max (checkRows n) (checkRows b))
  | .save2 (A := a) (B := b) n c => max (nominalRow (.proc a b)) (max (checkRows n) (checkRows c))

private def emitChecked (η : Env I [] F) {V} : {Γ : List (Item1IntrinsicPropositional.Ty F)} →
    {q : Cmd} → (c : Checked Γ q) → (d : Nat) → q.bound ≤ d → checkRows c ≤ V → Code I V (Γ.map (image η)) d
  | _,_,.absurd f _,_,_,_ => .call (Nat.zero_le _) (mapVar (image η) f) () .nil
  | _,_,.jump1 (A := a) f x _ _,_,_,h =>
    .call (t := kont (image η a)) ((imageRow η (.kont a)) ▸ h)
      (mapVar (image η) f) () (.cons (mapVar _ x) .nil)
  | _,_,.jump2 (A := a) (B := b) f x k _ _ _,_,_,h =>
    .call (t := proc (image η a) (image η b)) ((imageRow η (.proc a b)) ▸ h)
      (mapVar (image η) f) () (.cons (mapVar _ x) (.cons (mapVar _ k) .nil))
  | _,_,.save1 _ _,0,h,_ | _,_,.save2 _ _,0,h,_ => by simp [Cmd.bound] at h
  | Γ,_,.save1 (A := a) (body := q) n b,d+1,fuel,cap => by
    simp only [Cmd.bound] at fuel
    change max _ (max _ _) ≤ V at cap
    exact .alloc (t := kont (image η a)) (e := q.bound) (by omega)
      ((imageRow η (.kont a)) ▸ (Nat.max_le.mp cap).1) (Vars.id _)
      (fun _ => emitChecked η b _ (Nat.le_refl _) (Nat.max_le.mp (Nat.max_le.mp cap).2).2)
      (emitChecked η n d (by omega) (Nat.max_le.mp (Nat.max_le.mp cap).2).1)
  | Γ,_,.save2 (A := a) (B := b) (body := q) n c,d+1,fuel,cap => by
    simp only [Cmd.bound] at fuel
    change max _ (max _ _) ≤ V at cap
    exact .alloc (t := proc (image η a) (image η b)) (e := q.bound) (by omega)
      ((imageRow η (.proc a b)) ▸ (Nat.max_le.mp cap).1) (Vars.id _)
      (fun _ => emitChecked η c _ (Nat.le_refl _) (Nat.max_le.mp (Nat.max_le.mp cap).2).2)
      (emitChecked η n d (by omega) (Nat.max_le.mp (Nat.max_le.mp cap).2).1)

def proposition {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A) {template : Nat → Cmd}
    (found : Item1IntrinsicPropositional.template ax = some template) : Producer A where
  bound := max (template 0).bound (checkRows (Item1IntrinsicPropositional.atRoot ax found))
  emit I η V d cap fuel Γ k := by
    let code := emitChecked η (Item1IntrinsicPropositional.atRoot ax found) d
      (Nat.le_trans (Nat.le_max_left ..) fuel) (Nat.le_trans (Nat.le_max_right ..) cap)
    have k' : Var Γ (kont (image η (Item1IntrinsicPropositional.value A))) := (atFormula η A) ▸ k
    exact code.rename (.cons k' .nil)

open Item1IntrinsicRegular (Regular)

private theorem regularChecked (η : Env I [] F) {V Γ q} (c : Checked Γ q) (d : Nat)
    (fuel : q.bound ≤ d) (cap : checkRows c ≤ V) : Regular (emitChecked η c d fuel cap) := by
  induction c generalizing d with
  | absurd | jump1 | jump2 => trivial
  | save1 n b hn hb | save2 n b hn hb =>
    cases d with
    | zero => simp [Cmd.bound] at fuel
    | succ d => exact ⟨trivial,fun _ => hb _ _ _,hn _ _ _⟩

theorem regularProposition {A : OpenFormula sig F} (ax : HilbertBaseAxiom sig A)
    {template : Nat → Cmd} (found : Item1IntrinsicPropositional.template ax = some template)
    (η : Env I [] F) (V d : Nat) (cap : (proposition ax found).bound ≤ V)
    (fuel : (proposition ax found).bound ≤ d) {Γ} (k : Var Γ (kont (read A η))) :
    Regular ((proposition ax found).emit I η V d cap fuel k) := by
  unfold proposition
  dsimp only
  apply Item1IntrinsicRegular.Regular.rename
  apply regularChecked

end Item1IntrinsicQuantifiedProof
