import Z2BM4.Converse.CertificateSyntax
import Z2BM4.Source.ComparisonEvidence

/-! Numerical terms used both by the checker and by the induction asserting
soundness of earlier lines. -/
namespace Z2BM4.CertificateSyntax
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N NT)
open DiagramColumns (Num pair)
universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev zeroAt {B F : SortContext sig} : NT B F := .app (σ := sig) Func.zero .nil
abbrev succAt (t : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons t .nil)
abbrev oneAt {B F : SortContext sig} : NT B F := succAt zeroAt
def factAt (k x y : NT B F) := DiagramColumns.pairAt zeroAt (DiagramColumns.pairAt k (DiagramColumns.pairAt x y))
def readyAt (key : NT B F) := DiagramColumns.pairAt oneAt key
def colAt (i : NT B F) := succAt (DiagramColumns.pairAt zeroAt i)
def imageAt (key j : NT B F) := succAt (DiagramColumns.pairAt oneAt (DiagramColumns.pairAt key j))
def keyAt (k a b n m lo hi : NT B F) := DiagramColumns.pairAt k (DiagramColumns.pairAt a (DiagramColumns.pairAt b
  (DiagramColumns.pairAt (DiagramColumns.pairAt n lo) (DiagramColumns.pairAt m hi))))
def markAt (e k i j : NT B F) := DiagramFormula.entry e (DiagramColumns.pairAt k (DiagramColumns.pairAt i j)) oneAt

def seenAt (p t item : NT B F) : Formula sig B F := .existsE N <| .conj
  (DiagramColumns.belowAt (.bvar .here) (t.weakenBound N))
  (DiagramFormula.entry (p.weakenBound N) (.bvar .here) (item.weakenBound N))

theorem mark_read (e k i j : NT B F) (η : Env M B F) :
    (markAt e k i j).satisfies η ↔ Mark (e.eval η) (k.eval η) (i.eval η) (j.eval η) := DiagramFormula.entry_read ..

theorem seen_read (p t item : NT B F) (η : Env M B F) :
    (seenAt p t item).satisfies η ↔ Seen (p.eval η) (t.eval η) (item.eval η) := by
  simp only [seenAt,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,Term.eval_weakenBound]
  rfl

abbrev Arithmetic {B F : SortContext sig} (φ : Formula sig B F) :=
  Item1ComparisonEvidence.Supported (· = N) (fun _ => False) φ

theorem below_arithmetic (a b : NT B F) : Arithmetic (DiagramColumns.belowAt a b) := by
  repeat' (first | exact rfl | constructor)

theorem beta_arithmetic (a b c : NT B F) : Arithmetic (DiagramFormula.entry a b c) := by
  repeat' (first | exact rfl | constructor)

theorem seen_arithmetic (p t item : NT B F) : Arithmetic (seenAt p t item) :=
  ⟨rfl,below_arithmetic ..,beta_arithmetic ..⟩

end Z2BM4.CertificateSyntax
