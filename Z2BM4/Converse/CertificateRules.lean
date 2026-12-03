import Z2BM4.Converse.CertificateRuntime

/-! Soundness of one numerical copy-proof instruction in the actual chart.
Every use of a prepared request reads the same chosen image word. -/
namespace Z2BM4.CertificateRules
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real zero succ below column member)
open DiagramFormula (historyEntry)
open GraphRow (EntryValue)
open CertificateSyntax (Rule Lower Upper Smaller fact ready col image)
open CertificateRuntime (State)
open CertificateValuation (Lift Chosen)
universe u
variable {M : Structure.{0,0,0,u} sig}

theorem rowOf (hM : Theory.Models M Z2) {st : State M} {k x y : Num M}
    (h : st.Meaning (succ k) x y) : historyEntry st.E k x y := by
  rcases h.2 with bad | ⟨j,eq,edge⟩
  · exact (hM _ .nonzero k bad).elim
  · have equal : k=j := hM _ .injective k j eq
    exact equal.symm ▸ edge

theorem actual (hM : Theory.Models M Z2) {st : State M} {s x y X Y : Num M}
    (ok : st.GoodFact s x y) (dx : column st.D x X) (dy : column st.D y Y) : st.Meaning s X Y := by
  obtain ⟨u,v,xu,yv,good⟩ := ok
  obtain rfl := st.unique hM xu dx
  obtain rfl := st.unique hM yv dy
  exact good

private theorem lifted {D : Real M} {w vec word i x : Num M} (l : Lift D w vec word)
    (hi : below i w) (read : DiagramFormula.EntryValue vec i x) :
    ∃ X, column D x X ∧ EntryValue word i X := by
  obtain ⟨X,fx,_⟩ := l.1 i hi
  exact ⟨X,(l.2 i x hi read X).mp fx,fx⟩

private theorem copyPoint (hM : Theory.Models M Z2) {st : State M} {r : CertificateSyntax.Req (M := M)} {v j : Num M}
    (sm : Smaller r) (ch : Chosen st.W st.E st.D r v) (hj : below j r.upperWidth) :
    ∃ Y, column st.D (image r j) Y ∧ EntryValue v j Y := by
  obtain ⟨_,_,_,_,_,_,_,_,out⟩ := ch.1
  obtain ⟨Y,vy,_⟩ := out.bounded.1 j hj
  exact ⟨Y,st.imageVal hM sm hj ch vy,vy⟩

theorem ruleSound (hM : Theory.Models M Z2) (st : State M) {known : Num M → Prop} {item}
    (ih : ∀ x, known x → st.TrueItem x) (rule : Rule st.h st.w st.bits known item) : st.TrueItem item := by
  have facts s x y (ok : known (fact s x y)) : st.GoodFact s x y := (st.fact_iff hM s x y).mp (ih _ ok)
  have copies r (ok : known (ready r)) : st.GoodReady r := (st.ready_iff hM r).mp (ih _ ok)
  cases rule with
  | order i j ij jw =>
    have iw := DiagramPairing.below_trans hM ij jw
    obtain ⟨X,fx,_⟩ := st.rep.total i iw
    obtain ⟨Y,fy,_⟩ := st.rep.total j jw
    exact (st.fact_iff hM ..).mpr ⟨X,Y,st.colVal hM iw fx,st.colVal hM jw fy,
      (st.rep.pairs i iw X fx j jw Y fy).1 ij,.inl rfl⟩
  | bounded i iw =>
    obtain ⟨X,fx,_⟩ := st.rep.total i iw
    exact (st.fact_iff hM ..).mpr ⟨X,st.b,st.colVal hM iw fx,st.baseVal hM,st.rep.bounded i iw X fx,.inl rfl⟩
  | ancestor k i j kh iw jw marked =>
    obtain ⟨X,fx,_⟩ := st.rep.total i iw
    obtain ⟨Y,fy,_⟩ := st.rep.total j jw
    have row := (st.rep.pairs i iw X fx j jw Y fy).2 k kh marked
    have lt := ((SegmentRows.reflection st.wo st.ord st.rows (st.rep.bounded j jw Y fy).1).mp row).1
    exact (st.fact_iff hM ..).mpr ⟨X,Y,st.colVal hM iw fx,st.colVal hM jw fy,lt,.inr ⟨k,rfl,row⟩⟩
  | trans s x y z xy yz =>
    obtain ⟨X,Y,dx,dy,left⟩ := facts _ _ _ xy
    obtain ⟨Y',Z,dy',dz,right⟩ := facts _ _ _ yz
    obtain rfl := st.unique hM dy dy'
    refine (st.fact_iff hM ..).mpr ⟨_,_,dx,dz,st.wo.trans left.1 right.1,?_⟩
    rcases left.2 with ord | ⟨k,rfl,row⟩
    · exact .inl ord
    · exact .inr ⟨k,rfl,SegmentRows.transitive st.wo st.ord st.rows left.1.2.1 right.1.2.1 row (rowOf hM right)⟩
  | forget k x y xy =>
    obtain ⟨X,Y,dx,dy,rel⟩ := facts _ _ _ xy
    exact (st.fact_iff hM ..).mpr ⟨X,Y,dx,dy,rel.1,.inl rfl⟩
  | prepare r ok =>
    exact (st.ready_iff hM r).mpr (st.prepare hM ok facts)
  | prefixOrder r i j x ok li hj =>
    obtain ⟨sm,v,ch⟩ := copies r ok
    obtain ⟨_,_,l,_,_,_,lo,_,out⟩ := ch.1
    obtain ⟨X,dx,lx⟩ := lifted lo li.1 li.2
    obtain ⟨Y,dy,vy⟩ := copyPoint hM sm ch hj
    exact (st.fact_iff hM ..).mpr ⟨X,Y,dx,dy,out.prefixOrder i li.1 X lx j hj Y vy,.inl rfl⟩
  | imageBound r j ok hj =>
    obtain ⟨sm,v,ch⟩ := copies r ok
    obtain ⟨A,_,_,_,da,_,_,_,out⟩ := ch.1
    obtain ⟨X,dx,rx⟩ := copyPoint hM sm ch hj
    exact (st.fact_iff hM ..).mpr ⟨X,A,dx,da,out.bounded.2 j hj X rx,.inl rfl⟩
  | prefixRow r i j x y k ok li uj xy =>
    obtain ⟨sm,v,ch⟩ := copies r ok
    obtain ⟨_,_,_,_,_,_,lo,up,out⟩ := ch.1
    obtain ⟨X,dx,lx⟩ := lifted lo li.1 li.2
    obtain ⟨Y,dy,uy⟩ := lifted up uj.1 uj.2
    obtain ⟨Z,dz,vz⟩ := copyPoint hM sm ch uj.1
    have edge := rowOf hM (actual hM (facts _ _ _ xy) dx dy)
    exact (st.fact_iff hM ..).mpr ⟨X,Z,dx,dz,out.prefixOrder i li.1 X lx j uj.1 Z vz,
      .inr ⟨k,rfl,out.prefixRows i li.1 X lx j uj.1 Y uy Z vz k edge⟩⟩
  | inside r i j x y s ok ui uj xy =>
    obtain ⟨sm,v,ch⟩ := copies r ok
    obtain ⟨_,_,_,_,_,_,_,up,out⟩ := ch.1
    obtain ⟨X,dx,ux⟩ := lifted up ui.1 ui.2
    obtain ⟨Y,dy,uy⟩ := lifted up uj.1 uj.2
    obtain ⟨U,du,vu⟩ := copyPoint hM sm ch ui.1
    obtain ⟨V,dv,vv⟩ := copyPoint hM sm ch uj.1
    have old := actual hM (facts _ _ _ xy) dx dy
    have both := out.inside i ui.1 X ux U vu j uj.1 Y uy V vv
    refine (st.fact_iff hM ..).mpr ⟨U,V,du,dv,both.1 old.1,?_⟩
    exact old.2.imp_right (fun ⟨k,eq,e⟩ => ⟨k,eq,both.2 k e⟩)
  | boundary r j x k ok uj kr xb =>
    obtain ⟨sm,v,ch⟩ := copies r ok
    obtain ⟨A,B,_,_,da,db,_,up,out⟩ := ch.1
    obtain ⟨X,dx,ux⟩ := lifted up uj.1 uj.2
    obtain ⟨Y,dy,vy⟩ := copyPoint hM sm ch uj.1
    have edge := rowOf hM (actual hM (facts _ _ _ xb) dx db)
    exact (st.fact_iff hM ..).mpr ⟨Y,A,dy,da,out.bounded.2 j uj.1 Y vy,
      .inr ⟨k,rfl,out.boundary j uj.1 X ux Y vy k kr edge⟩⟩

end Z2BM4.CertificateRules
