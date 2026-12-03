import Z2BM4.Converse.CertificateTraceInduction
import Z2BM4.Converse.CertificateRules

/-! An accepted numerical certificate transfers the entire bounded
representation to a strictly smaller point in the same chart. -/
namespace Z2BM4.CertificateTraceSound
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real below column member zero succ)
open DiagramFormula (historyEntry)
open GraphRow (EntryValue)
open CertificateSyntax (Seen Trace Accepted Conclusion fact Beta)
open CertificateRuntime (State)
universe u
variable {M : Structure.{0,0,0,u} sig}

theorem traceSound (hM : Theory.Models M Z2) (st : State M) {n p : Num M}
    (trace : Trace st.h st.w st.bits n p) : ∀ item, Seen p n item → st.TrueItem item := by
  obtain ⟨G,g⟩ := st.truthSet hM
  have all := CertificateSyntax.traceInduction hM G trace (fun _ v previous rule =>
    (g v).mpr (CertificateRules.ruleSound hM st (fun x px => (g x).mp (previous x px)) rule))
  exact fun v ok => (g v).mp (all v ok)

theorem acceptedSound (hM : Theory.Models M Z2) (st : State M) {w' bits' : Num M}
    (ok : Accepted st.h st.w st.bits w' bits') :
    ∃ d g, st.W.lt d st.b ∧ CertificateRank.Rep st.W st.E st.h w' bits' g d := by
  obtain ⟨n,p,labels,b,trace,last⟩ := ok
  have good (s x y : Num M) (line : Seen p n (fact s x y)) :=
    (st.fact_iff hM s x y).mp (traceSound hM st trace _ line)
  obtain ⟨d,b₀,bd,zeroAt,smaller⟩ := good _ _ _ last.decrease
  obtain rfl := st.unique hM (st.baseVal hM) zeroAt
  have has (i x : Num M) (iw : below i w') (lx : Beta labels i x) : ∃ X, column st.D x X := by
    obtain ⟨X,_,dx,_,_⟩ := good _ _ _ (last.bounded i x iw lx)
    exact ⟨X,dx⟩
  obtain ⟨g,lift⟩ := st.liftWord hM last.total has
  refine ⟨d,g,smaller.1,smaller.1.1,lift.1,?_,?_⟩
  · intro i iw X gx
    obtain ⟨x,lx,_⟩ := last.total i iw
    exact (CertificateRules.actual hM (good _ _ _ (last.bounded i x iw lx)) ((lift.2 i x iw lx X).mp gx) bd).1
  · intro i iw X gx j jw Y gy
    obtain ⟨x,lx,_⟩ := last.total i iw
    obtain ⟨y,ly,_⟩ := last.total j jw
    have lines := last.pairs i j x y iw jw lx ly
    have meaning s (line : Seen p n (fact s x y)) := CertificateRules.actual hM (good s x y line)
      ((lift.2 i x iw lx X).mp gx) ((lift.2 j y jw ly Y).mp gy)
    exact ⟨fun ij => (meaning _ (lines.1 ij)).1,
      fun k kh edge => CertificateRules.rowOf hM (meaning _ (lines.2 k kh edge))⟩

/-- Local decrease without supplying an interpretation of certificate labels.
The valuation of every symbolic address is constructed in the given model. -/
theorem transfer (hM : Theory.Models M Z2) {W : OrdinalChart.Code M} (wo : OrdinalChart.IsWellOrder W)
    {o E : Real M} {t h w bits f b w' bits' : Num M}
    (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W t o E)
    (rep : CertificateRank.Rep W E h w bits f b) (ok : Accepted h w bits w' bits') :
    ∃ d g, W.lt d b ∧ CertificateRank.Rep W E h w' bits' g d := by
  obtain ⟨D,fixed⟩ := CertificateValuation.valuation hM W E w f b
  let st : State M := ⟨W,o,E,D,t,h,w,bits,f,b,wo,ord,rows,rep,fixed⟩
  exact acceptedSound hM st ok

end Z2BM4.CertificateTraceSound
