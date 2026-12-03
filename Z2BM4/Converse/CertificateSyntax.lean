import Z2BM4.Converse.ReflectionChoice

/-! A certificate is a numerical Gödel β table of facts and prepared block
requests. Every premise of a line occurs earlier in the same table. -/
namespace Z2BM4.CertificateSyntax
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num zero succ below pair)
universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev Beta := @DiagramFormula.EntryValue M
abbrev Tuple := @DiagramFormula.TupleWith M Beta
abbrev Req := ReflectionChoice.Request M
abbrev one (M : Structure.{0,0,0,u} sig) := succ (zero M)
def fact (s x y : Num M) := pair (zero M) (pair s (pair x y))
def ready (r : Req (M := M)) := pair (one M) r.key
def col (i : Num M) := succ (pair (zero M) i)
def image (r : Req (M := M)) (j : Num M) := succ (pair (one M) (pair r.key j))
def Mark (edges k i j : Num M) := Beta edges (pair k (pair i j)) (one M)
def Seen (proof t item : Num M) := ∃ i, below i t ∧ Beta proof i item
def Lower (r : Req (M := M)) (i x : Num M) := below i r.lowerWidth ∧ Beta r.lowerWord i x
def Upper (r : Req (M := M)) (i x : Num M) := below i r.upperWidth ∧ Beta r.upperWord i x

def Smaller (r : Req (M := M)) := ∀ j, below j r.upperWidth →
  below r.lowerBound (image r j) ∧ below r.upperBound (image r j) ∧
  (∀ i x, Lower r i x → below x (image r j)) ∧
  (∀ i x, Upper r i x → below x (image r j))

structure ValidRequest (known : Num M → Prop) (r : Req (M := M)) : Prop where
  pivot : known (fact (succ r.row) r.lowerBound r.upperBound)
  lowerTotal : Tuple r.lowerWidth r.lowerWord
  upperTotal : Tuple r.upperWidth r.upperWord
  lower : ∀ i x, Lower r i x → known (fact (zero M) x r.lowerBound)
  upper : ∀ i x, Upper r i x → (known (fact (zero M) r.lowerBound x) ∨ r.lowerBound = x) ∧
    known (fact (zero M) x r.upperBound)
  smaller : Smaller r

/-- Individual numerical inference rules. The bound label and order kind are both zero
and occur in distinct slots of the arithmetic code. -/
inductive Rule (h width edges : Num M) (known : Num M → Prop) : Num M → Prop
  | order (i j) : below i j → below j width → Rule h width edges known (fact (zero M) (col i) (col j))
  | bounded (i) : below i width → Rule h width edges known (fact (zero M) (col i) (zero M))
  | ancestor (k i j) : below k h → below i width → below j width → Mark edges k i j →
      Rule h width edges known (fact (succ k) (col i) (col j))
  | trans (s x y z) : known (fact s x y) → known (fact s y z) → Rule h width edges known (fact s x z)
  | forget (k x y) : known (fact (succ k) x y) → Rule h width edges known (fact (zero M) x y)
  | prepare (r : Req (M := M)) : ValidRequest known r → Rule h width edges known (ready r)
  | prefixOrder (r : Req (M := M)) (i j x) : known (ready r) → Lower r i x → below j r.upperWidth →
      Rule h width edges known (fact (zero M) x (image r j))
  | imageBound (r : Req (M := M)) (j) : known (ready r) → below j r.upperWidth →
      Rule h width edges known (fact (zero M) (image r j) r.lowerBound)
  | prefixRow (r : Req (M := M)) (i j x y k) : known (ready r) → Lower r i x → Upper r j y →
      known (fact (succ k) x y) → Rule h width edges known (fact (succ k) x (image r j))
  | inside (r : Req (M := M)) (i j x y s) : known (ready r) → Upper r i x → Upper r j y →
      known (fact s x y) → Rule h width edges known (fact s (image r i) (image r j))
  | boundary (r : Req (M := M)) (j x k) : known (ready r) → Upper r j x → below k r.row →
      known (fact (succ k) x r.upperBound) → Rule h width edges known (fact (succ k) (image r j) r.lowerBound)

def Trace (h width edges n p : Num M) := ∀ i, below i n → ∀ item, Beta p i item →
  Rule h width edges (Seen p i) item

structure Conclusion (h width edges n p labels bound : Num M) : Prop where
  total : Tuple width labels
  decrease : Seen p n (fact (zero M) bound (zero M))
  bounded : ∀ i x, below i width → Beta labels i x → Seen p n (fact (zero M) x bound)
  pairs : ∀ i j x y, below i width → below j width → Beta labels i x → Beta labels j y →
    (below i j → Seen p n (fact (zero M) x y)) ∧
    ∀ k, below k h → Mark edges k i j → Seen p n (fact (succ k) x y)

def Accepted (h w e w' e' : Num M) := ∃ n p labels b, Trace h w e n p ∧ Conclusion h w' e' n p labels b

end Z2BM4.CertificateSyntax
