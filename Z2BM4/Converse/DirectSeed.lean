import Z2BM4.Converse.NamedHullCut
import Z2BM4.Converse.HullClosure

/-! The first-gap dichotomy for the actual fixed-height vocabulary. -/
namespace Z2BM4.DirectSeed
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real member below)
open OrdinalChart (Code IsWellOrder)
open OrdinalTypes (OrdType typeOf)
universe u
variable {M : Structure.{0,0,0,u} sig}

/-- The three seed labels, interpreted in one well-order of the model, and
the row history needed to continue the expansion in that same order. -/
def Seed (M : Structure.{0,0,0,u} sig) (h : Nat) : Prop :=
  ∃ (B : Code M) (o hist : Real M) (p a b : Num M), IsWellOrder B ∧
    (∀ x y, DiagramFormula.labelLess o x y ↔ B.lt x y) ∧
    DiagramRecursion.RowsOn B (FormalEndpoint.number M h) o hist ∧ B.lt p a ∧ B.lt a b ∧
    ∀ k, below k (FormalEndpoint.number M h) → DiagramFormula.historyEntry hist k p a

private abbrev names (hM : Theory.Models M Z2) (H : Nat) :=
  HullClosure.Named hM (FormalEndpoint.vocabulary H) Env.empty

theorem namedCopy (hM : Theory.Models M Z2) (H : Nat) (δ : OrdType hM) :
    FormalHullCut.NamedCopy hM (FormalEndpoint.vocabulary H) Env.empty (names hM H) δ :=
  fun u w I uc pin => HullClosure.copy hM δ _ _ (FormalEndpoint.invariant hM H) u I w uc pin

private theorem assemble (hM : Theory.Models M Z2) (H : Nat)
    (genuine : ∀ (T : Code M) (wo : IsWellOrder T) (a b : Num M) (ab : T.lt a b),
      names hM H (typeOf hM ⟨T,wo,b,ab.2.1⟩) →
      (∀ t, OrdinalTypes.lt hM t (typeOf hM ⟨T,wo,b,ab.2.1⟩) →
        (names hM H t ↔ OrdinalTypes.lt hM t (typeOf hM ⟨T,wo,a,ab.1⟩))) → Seed M H) : Seed M H := by
  obtain ⟨α,_,_,ends⟩ := DiagramHull.firstGap hM (HullClosure.withEquality (FormalEndpoint.vocabulary H)) Env.empty
  rcases ends with formal | ⟨β,named,smaller,gap⟩
  · obtain ⟨l,rfl⟩ := Quotient.exists_rep α
    exact FormalEndpoint.boundedSeed hM l.wellOrder l.inField H
      (FormalHullCut.closedCut hM H l.wellOrder l.inField (names hM H) (typeOf hM l) formal
        (namedCopy hM H _))
  · obtain ⟨l,rfl⟩ := Quotient.exists_rep α
    obtain ⟨r,rfl⟩ := Quotient.exists_rep β
    obtain ⟨a,ab,iso⟩ := (OrdinalTypes.type_lt hM (x := l) (y := r)).mp smaller
    apply genuine r.code r.wellOrder a r.point ab named
    intro t tb
    have eq : typeOf hM l = typeOf hM ⟨r.code,r.wellOrder,a,ab.1⟩ := (OrdinalTypes.type_eq hM).mpr iso
    exact eq ▸ gap t tb

/-- At each fixed external height, every model of full second-order arithmetic
contains one well-order with three positions realising the seed. -/
theorem directSeed (hM : Theory.Models M Z2) (H : Nat) : Seed M H := by
  apply assemble hM H
  intro T wo a b ab nb gap
  let δ := typeOf hM ⟨T,wo,b,ab.2.1⟩
  obtain ⟨o,E,ord,rows⟩ := DiagramRecursion.rows hM T wo (FormalEndpoint.number M H)
  have cut := NamedHullCut.closedCut hM H wo ab (names hM H) δ nb gap (namedCopy hM H δ) ord rows
  obtain ⟨p,pa,edge⟩ := SegmentRows.seedBelowCut hM wo ord rows cut
  exact ⟨T,o,E,p,a,b,wo,ord,rows,pa,ab,edge⟩

end Z2BM4.DirectSeed
