import Z2BM4.Converse.CertificateSyntaxFormula
import Z2BM4.Converse.CertificateSyntaxEntries

/-! The arithmetic checker for a single positive inference and for a complete
certificate between two numerical diagrams. -/
namespace Z2BM4.CertificateSyntax
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N NT)
open DiagramColumns (Num zero succ below pair)
open Language
universe u
variable {M : Structure.{0,0,0,u} sig}

local infixr:38 " ⋏ " => Language.and
local infixr:33 " ⋎ " => Language.or
local infixr:29 " ⟹ " => Language.implies
private abbrev z := Expr.zero
private abbrev s := Expr.succ
private abbrev pr := Expr.pair
private abbrev exN := existsN

private def fac (k x y : Expr) := pr z (pr k (pr x y))
private def column (i : Expr) := s (pr z i)
private def prior (p t what : Expr) := exN fun i => less i t ⋏ beta p i what
private def mark (edges k i j : Expr) := beta edges (pr k (pr i j)) (s z)
private def tuple (n f : Expr) := allN fun i => less i n ⟹ exN fun x =>
  beta f i x ⋏ allN fun y => beta f i y ⟹ equal y x

private structure R where
  k : Expr
  a : Expr
  b : Expr
  n : Expr
  m : Expr
  lo : Expr
  hi : Expr

private def R.key (r : R) := pr r.k (pr r.a (pr r.b (pr (pr r.n r.lo) (pr r.m r.hi))))
private def R.item (r : R) := pr (s z) r.key
private def R.im (r : R) (j : Expr) := s (pr (s z) (pr r.key j))
private def R.lower (r : R) (i x : Expr) := less i r.n ⋏ beta r.lo i x
private def R.upper (r : R) (i x : Expr) := less i r.m ⋏ beta r.hi i x
private def request (p : R → Test) := exN fun k => exN fun a => exN fun b => exN fun n =>
  exN fun m => exN fun f => exN fun g => p ⟨k,a,b,n,m,f,g⟩

private def prepared (r : R) (known : Expr → Test) : Test :=
  known (fac (s r.k) r.a r.b) ⋏ tuple r.n r.lo ⋏ tuple r.m r.hi ⋏
  (allN fun i => allN fun x => r.lower i x ⟹ known (fac z x r.a)) ⋏
  (allN fun i => allN fun x => r.upper i x ⟹
    (known (fac z r.a x) ⋎ equal r.a x) ⋏ known (fac z x r.b)) ⋏
  (allN fun j => less j r.m ⟹
    less r.a (r.im j) ⋏ less r.b (r.im j) ⋏
    (allN fun i => allN fun x => r.lower i x ⟹ less x (r.im j)) ⋏
    (allN fun i => allN fun x => r.upper i x ⟹ less x (r.im j)))

private def copies (r : R) (known : Expr → Test) (v : Expr) : Test :=
  (exN fun i => exN fun j => exN fun x => equal v (fac z x (r.im j)) ⋏ r.lower i x ⋏ less j r.m) ⋎
  (exN fun j => equal v (fac z (r.im j) r.a) ⋏ less j r.m) ⋎
  (exN fun i => exN fun j => exN fun x => exN fun y => exN fun k =>
    equal v (fac (s k) x (r.im j)) ⋏ r.lower i x ⋏ r.upper j y ⋏ known (fac (s k) x y)) ⋎
  (exN fun i => exN fun j => exN fun x => exN fun y => exN fun k =>
    equal v (fac k (r.im i) (r.im j)) ⋏ r.upper i x ⋏ r.upper j y ⋏ known (fac k x y)) ⋎
  (exN fun j => exN fun x => exN fun k =>
    equal v (fac (s k) (r.im j) r.a) ⋏ r.upper j x ⋏ less k r.k ⋏ known (fac (s k) x r.b))

private def ruleTest (h w e p t v : Expr) : Test :=
  let known := prior p t
  (exN fun i => exN fun j => equal v (fac z (column i) (column j)) ⋏ less i j ⋏ less j w) ⋎
  (exN fun i => equal v (fac z (column i) z) ⋏ less i w) ⋎
  (exN fun k => exN fun i => exN fun j => equal v (fac (s k) (column i) (column j)) ⋏
    less k h ⋏ less i w ⋏ less j w ⋏ mark e k i j) ⋎
  (exN fun k => exN fun x => exN fun y => exN fun u =>
    equal v (fac k x u) ⋏ known (fac k x y) ⋏ known (fac k y u)) ⋎
  (exN fun k => exN fun x => exN fun y => equal v (fac z x y) ⋏ known (fac (s k) x y)) ⋎
  request fun r => (equal v r.item ⋏ prepared r known) ⋎ (known r.item ⋏ copies r known v)

private def six (a b c d e f : α) : Nat → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | _ => f

private def linePredicate := ruleTest (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) 6

def ruleAt (h w e p t v : NT B F) : Formula sig B F := linePredicate.write (six h w e p t v)

private def Guards (known : Num M → Prop) (r : Req (M := M)) :=
  known (fact (succ r.row) r.lowerBound r.upperBound) ∧ Tuple r.lowerWidth r.lowerWord ∧ Tuple r.upperWidth r.upperWord ∧
  (∀ i x, Lower r i x → known (fact (zero M) x r.lowerBound)) ∧
  (∀ i x, Upper r i x → (known (fact (zero M) r.lowerBound x) ∨ r.lowerBound = x) ∧ known (fact (zero M) x r.upperBound)) ∧
  Smaller r

private def CopyCases (known : Num M → Prop) (r : Req (M := M)) (v : Num M) : Prop :=
  (∃ i j x, v = fact (zero M) x (image r j) ∧ Lower r i x ∧ below j r.upperWidth) ∨
  (∃ j, v = fact (zero M) (image r j) r.lowerBound ∧ below j r.upperWidth) ∨
  (∃ i j x y k, v = fact (succ k) x (image r j) ∧ Lower r i x ∧ Upper r j y ∧ known (fact (succ k) x y)) ∨
  (∃ i j x y k, v = fact k (image r i) (image r j) ∧ Upper r i x ∧ Upper r j y ∧ known (fact k x y)) ∨
  (∃ j x k, v = fact (succ k) (image r j) r.lowerBound ∧ Upper r j x ∧ below k r.row ∧ known (fact (succ k) x r.upperBound))

private def Cases (h w e v : Num M) (known : Num M → Prop) : Prop :=
  (∃ i j, v = fact (zero M) (col i) (col j) ∧ below i j ∧ below j w) ∨
  (∃ i, v = fact (zero M) (col i) (zero M) ∧ below i w) ∨
  (∃ k i j, v = fact (succ k) (col i) (col j) ∧ below k h ∧ below i w ∧ below j w ∧ Mark e k i j) ∨
  (∃ k x y u, v = fact k x u ∧ known (fact k x y) ∧ known (fact k y u)) ∨
  (∃ k x y, v = fact (zero M) x y ∧ known (fact (succ k) x y)) ∨
  ∃ k a b n m f g, let r : Req (M := M) := ⟨k,a,b,n,m,f,g⟩
                   (v = ready r ∧ Guards known r) ∨ (known (ready r) ∧ CopyCases known r v)

private theorem caseRule (h w e v : Num M) (known : Num M → Prop) :
    Cases h w e v known ↔ Rule h w e known v := by
  constructor
  · rintro (⟨i,j,rfl,ij,jw⟩ | ⟨i,rfl,iw⟩ | ⟨k,i,j,rfl,kh,iw,jw,edge⟩ |
      ⟨k,x,y,u,rfl,xy,yu⟩ | ⟨k,x,y,rfl,xy⟩ | ⟨k,a,b,n,m,f,g,alt⟩)
    · exact .order i j ij jw
    · exact .bounded i iw
    · exact .ancestor k i j kh iw jw edge
    · exact .trans k x y u xy yu
    · exact .forget k x y xy
    · let r : Req (M := M) := ⟨k,a,b,n,m,f,g⟩
      rcases alt with ⟨rfl,piv,ltot,utot,lo,hi,sm⟩ | ⟨prep,rest⟩
      · exact .prepare r ⟨piv,ltot,utot,lo,hi,sm⟩
      · rcases rest with ⟨i,j,x,rfl,lo,jm⟩ | ⟨j,rfl,jm⟩ | ⟨i,j,x,y,l,rfl,lo,hi,edge⟩ |
            ⟨i,j,x,y,l,rfl,xi,yj,edge⟩ | ⟨j,x,l,rfl,upper,lk,edge⟩
        · exact .prefixOrder r i j x prep lo jm
        · exact .imageBound r j prep jm
        · exact .prefixRow r i j x y l prep lo hi edge
        · exact .inside r i j x y l prep xi yj edge
        · exact .boundary r j x l prep upper lk edge
  · intro derivation
    cases derivation with
    | order i j a b => exact .inl ⟨i,j,rfl,a,b⟩
    | bounded i b => exact .inr (.inl ⟨i,rfl,b⟩)
    | ancestor k i j kh iw jw mark => exact .inr (.inr (.inl ⟨k,i,j,rfl,kh,iw,jw,mark⟩))
    | trans k x y u xy yu => exact .inr (.inr (.inr (.inl ⟨k,x,y,u,rfl,xy,yu⟩)))
    | forget k x y prior => exact .inr (.inr (.inr (.inr (.inl ⟨k,x,y,rfl,prior⟩))))
    | prepare r ok => exact .inr (.inr (.inr (.inr (.inr ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,.inl
        ⟨rfl,ok.pivot,ok.lowerTotal,ok.upperTotal,ok.lower,ok.upper,ok.smaller⟩⟩))))
    | prefixOrder r i j x ok lo jm => exact .inr (.inr (.inr (.inr (.inr
        ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,.inr ⟨ok,.inl ⟨i,j,x,rfl,lo,jm⟩⟩⟩))))
    | imageBound r j ok jm => exact .inr (.inr (.inr (.inr (.inr
        ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,.inr ⟨ok,.inr (.inl ⟨j,rfl,jm⟩)⟩⟩))))
    | prefixRow r i j x y k ok lo hi edge => exact .inr (.inr (.inr (.inr (.inr
        ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,.inr ⟨ok,.inr (.inr (.inl ⟨i,j,x,y,k,rfl,lo,hi,edge⟩))⟩⟩))))
    | inside r i j x y k ok lo hi edge => exact .inr (.inr (.inr (.inr (.inr
        ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,.inr ⟨ok,.inr (.inr (.inr (.inl ⟨i,j,x,y,k,rfl,lo,hi,edge⟩)))⟩⟩))))
    | boundary r j x k ok up lk edge => exact .inr (.inr (.inr (.inr (.inr
        ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,.inr ⟨ok,.inr (.inr (.inr (.inr ⟨j,x,k,rfl,up,lk,edge⟩)))⟩⟩))))

set_option maxRecDepth 5000 in
theorem rule_read (h w e p t v : NT B F) (η : Env M B F) :
    (ruleAt h w e p t v).satisfies η ↔ Rule (h.eval η) (w.eval η) (e.eval η)
      (Seen (p.eval η) (t.eval η)) (v.eval η) := by
  apply (linePredicate.read (six h w e p t v) η).trans
  exact caseRule (h.eval η) (w.eval η) (e.eval η) (v.eval η) (Seen (p.eval η) (t.eval η))

private def seven (a b c d e f g : α) : Nat → α
  | 0 => a | 1 => b | 2 => c | 3 => d | 4 => e | 5 => f | _ => g

private def terminal (h w e n p labels b : Expr) : Test :=
  tuple w labels ⋏ prior p n (fac z b z) ⋏
  (allN fun i => allN fun x => less i w ⟹ beta labels i x ⟹ prior p n (fac z x b)) ⋏
  (allN fun i => allN fun j => allN fun x => allN fun y =>
    less i w ⟹ less j w ⟹ beta labels i x ⟹ beta labels j y ⟹
    (less i j ⟹ prior p n (fac z x y)) ⋏
      (allN fun k => less k h ⟹ mark e k i j ⟹ prior p n (fac (s k) x y)))

private def finalPredicate := terminal (.var 0) (.var 1) (.var 2) (.var 3) (.var 4) (.var 5) (.var 6) 7

def conclusionAt (h w e n p labels b : NT B F) := finalPredicate.write (seven h w e n p labels b)

theorem conclusion_read (h w e n p labels b : NT B F) (η : Env M B F) :
    (conclusionAt h w e n p labels b).satisfies η ↔ Conclusion (h.eval η) (w.eval η) (e.eval η)
      (n.eval η) (p.eval η) (labels.eval η) (b.eval η) := by
  apply (finalPredicate.read (seven h w e n p labels b) η).trans
  exact ⟨fun ⟨t,d,v,p⟩ => ⟨t,d,v,p⟩,fun r => ⟨r.total,r.decrease,r.bounded,r.pairs⟩⟩

private abbrev bv {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v
private abbrev wk {B F : SortContext sig} (t : NT B F) := t.weakenBound N
private abbrev wk₂ {B F : SortContext sig} (t : NT B F) := wk (wk t)
private abbrev wk₄ {B F : SortContext sig} (t : NT B F) := wk₂ (wk₂ t)

def traceAt (h w e n p : NT B F) : Formula sig B F :=
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (wk n)) <| .forallE N <|
    .imp (DiagramFormula.entry (wk₂ p) (bv (.there .here)) (bv .here))
      (ruleAt (wk₂ h) (wk₂ w) (wk₂ e) (wk₂ p) (bv (.there .here)) (bv .here))

theorem trace_read (h w e n p : NT B F) (η : Env M B F) :
    (traceAt h w e n p).satisfies η ↔ Trace (h.eval η) (w.eval η) (e.eval η) (n.eval η) (p.eval η) := by
  simp only [traceAt,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,rule_read,wk₂,wk,Term.eval_weakenBound]
  rfl

/-- An arithmetic edge guard with no set parameters or set quantifiers. -/
def acceptedAt (h w e w' e' : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <| .existsE N <| .existsE N <|
    let n := bv (.there (.there (.there .here)))
    let p := bv (.there (.there .here))
    .conj (traceAt (wk₄ h) (wk₄ w) (wk₄ e) n p)
      (conclusionAt (wk₄ h) (wk₄ w') (wk₄ e') n p (bv (.there .here)) (bv .here))

theorem accepted_read (h w e w' e' : NT B F) (η : Env M B F) :
    (acceptedAt h w e w' e').satisfies η ↔ Accepted (h.eval η) (w.eval η) (e.eval η) (w'.eval η) (e'.eval η) := by
  simp only [acceptedAt,Formula.satisfies,trace_read,conclusion_read,wk₄,wk₂,wk,Term.eval_weakenBound]
  rfl

private theorem numberBelow (a b : NT B F) : DiagramFormula.numberQuantifiers (DiagramColumns.belowAt a b) = true := rfl
private theorem numberBeta (a b c : NT B F) : DiagramFormula.numberQuantifiers (DiagramFormula.entry a b c) = true := rfl
theorem accepted_numberQuantifiers (h w e w' e' : NT B F) :
    DiagramFormula.numberQuantifiers (acceptedAt h w e w' e') = true := by
  simp only [acceptedAt,traceAt,conclusionAt,ruleAt,DiagramFormula.numberQuantifiers,numberBelow,numberBeta,
    Pred.numberQuantifiers,Bool.true_and]

private theorem writtenArithmetic (p : Pred) (env : Nat → NT B F) : Arithmetic (p.write env) := by
  induction p generalizing B with
  | eq => rfl
  | lt => exact below_arithmetic ..
  | beta => exact beta_arithmetic ..
  | conj p q hp hq | disj p q hp hq | imp p q hp hq => exact ⟨hp _,hq _⟩
  | all _ _ ih | ex _ _ ih => exact ⟨rfl,ih _⟩

/-- The syntactic arithmetic contract used in the definition of the ordinal
presentation also excludes set symbols in atomic formulas. -/
theorem accepted_arithmetic (h w e w' e' : NT B F) : Arithmetic (acceptedAt h w e w' e') :=
  ⟨rfl,rfl,rfl,rfl,⟨rfl,below_arithmetic ..,rfl,beta_arithmetic ..,writtenArithmetic linePredicate _⟩,
    writtenArithmetic finalPredicate _⟩

end Z2BM4.CertificateSyntax
