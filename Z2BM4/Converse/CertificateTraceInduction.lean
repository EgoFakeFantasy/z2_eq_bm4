import Z2BM4.Converse.CertificateSyntaxEntries

/-! The first incorrect line of a coded proof would have only correct premises.
The set of incorrect positions is formed inside the model, so this also treats
nonstandard proofs. -/
namespace Z2BM4.CertificateSyntax
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below member)
universe u
variable {M : Structure.{0,0,0,u} sig}

private abbrev fv {B F : SortContext sig} {s} (v : Variable F s) : Term sig B F s := .fvar v
private abbrev bv {B F : SortContext sig} (v : Variable B N) : NT B F := .bvar v

private def badLine : OpenFormula sig [N,N,N,S] :=
  let i := fv (.here : Variable [N,N,N,S] N)
  let n := fv (.there .here : Variable [N,N,N,S] N)
  let p := fv (.there (.there .here) : Variable [N,N,N,S] N)
  let G := fv (.there (.there (.there .here)) : Variable [N,N,N,S] S)
  .conj (DiagramColumns.belowAt i n) <| .existsE N <|
    .conj (DiagramFormula.entry (p.weakenBound N) (i.weakenBound N) (bv .here))
      (.neg (.rel () (.cons (bv .here) (.cons (G.weakenBound N) .nil))))

theorem traceInduction (hM : Theory.Models M Z2) {h w e n p : Num M} (G : Real M) (trace : Trace h w e n p)
    (step : ∀ i item, (∀ j, Seen p i j → member j G) → Rule h w e (Seen p i) item → member item G) :
    ∀ item, Seen p n item → member item G := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := N) p).pushFree (sort := N) n
  obtain ⟨B,bad⟩ := DiagramColumns.comprehension_read badLine (hM _ (.comprehension _)) η
  have badAt i : member i B ↔ below i n ∧ ∃ item, Beta p i item ∧ ¬member item G := by
    apply (bad i).trans
    simp only [badLine,Formula.satisfies,DiagramColumns.below_read,DiagramFormula.entry_read,Term.eval_weakenBound]
    rfl
  rintro item ⟨j,jn,ji⟩
  apply Classical.byContradiction
  intro missing
  obtain ⟨i,fails,least⟩ := FirstGap.leastNumber hM B ⟨j,(badAt j).mpr ⟨jn,item,ji,missing⟩⟩
  obtain ⟨ix,v,line,falseAt⟩ := (badAt i).mp fails
  apply falseAt (step i v _ (trace i ix v line))
  rintro v' ⟨t,ti,tv⟩
  apply Classical.byContradiction
  intro falseAt'
  exact least t ti ((badAt t).mpr ⟨DiagramPairing.below_trans hM ti ix,v',tv,falseAt'⟩)

end Z2BM4.CertificateSyntax
