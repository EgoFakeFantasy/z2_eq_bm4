import Z2BM4.Converse.CertificateRecursion
import Z2BM4.Converse.CertificateRank

/-! A model-internal interpretation of symbolic label addresses. At a legal
copy the entire output word is chosen before any of its entries are read. -/
namespace Z2BM4.CertificateValuation
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramColumns (Num Real zero succ below pair column member)
open DiagramFormula (historyEntry)
open OrdinalChart (Code)
open CertificateInterpretation (Test V P Values T)
open CertificateSyntax (Req Tuple Beta col image)
open GraphRow (EntryValue)
universe u
variable {M : Structure.{0,0,0,u} sig}
set_option linter.constructorNameAsVariable false

def Safe (r : Req (M := M)) (limit : Num M) :=
  below r.lowerBound limit ∧ below r.upperBound limit ∧
  (∀ i x, CertificateSyntax.Lower r i x → below x limit) ∧
  ∀ i x, CertificateSyntax.Upper r i x → below x limit

def Lift (D : Real M) (width vector f : Num M) := GraphRow.Tuple width f ∧
  ∀ i x, below i width → Beta vector i x → ∀ y, EntryValue f i y ↔ column D x y

def Candidate (W : Code M) (E D : Real M) (r : Req (M := M)) (v : Num M) :=
  ∃ A B l u, column D r.lowerBound A ∧ column D r.upperBound B ∧
    Lift D r.lowerWidth r.lowerWord l ∧ Lift D r.upperWidth r.upperWord u ∧
    ReflectionBlock.Witness W E r.row A B r.lowerWidth r.upperWidth l u v

def Chosen (W : Code M) (E D : Real M) (r : Req (M := M)) (v : Num M) :=
  Candidate W E D r v ∧ ∀ u, below u v → ¬Candidate W E D r u

theorem choiceUnique {W : Code M} {E D : Real M} {r : Req (M := M)} {v u : Num M} (hM : Theory.Models M Z2)
    (a : Chosen W E D r v) (b : Chosen W E D r u) : v=u :=
  (DiagramPairing.below_trichotomy hM v u).elim (fun lt => (b.2 v lt a.1).elim)
    (fun p => p.elim id (fun lt => (a.2 u lt b.1).elim))

def env (W : Code M) (E D : Real M) (r : Req (M := M)) : Values M where
  n
    | .k => r.row | .a => r.lowerBound | .b => r.upperBound | .n => r.lowerWidth | .m => r.upperWidth
    | .lo => r.lowerWord | .hi => r.upperWord | _ => zero M
  p | .field => W.field | .order => W.order | .hist => E | _ => D

def reqOf (e : Values M) : Req (M := M) :=
  ⟨e.n .k,e.n .a,e.n .b,e.n .n,e.n .m,e.n .lo,e.n .hi⟩
def chartOf (e : Values M) : Code M := ⟨e.p .field,e.p .order⟩

def allInputs (n v : T) (p : Test) : Test :=
  .all .ix <| .all .sym <| .imp (.and (.small V.ix n) (.beta v V.ix V.sym)) p
def safeTest (limit : T) : Test :=
  .and (.small V.a limit) <| .and (.small V.b limit) <|
    .and (allInputs V.n V.lo (.small V.sym limit)) (allInputs V.m V.hi (.small V.sym limit))
def liftTest (n vec word : T) : Test :=
  .and (.tuple n word) <| allInputs n vec <| .all .actual <|
    .iff (.entry word V.ix V.actual) (.col .table V.sym V.actual)
def candTest (out : T) : Test :=
  .ex .A <| .ex .B <| .ex .lower <| .ex .upper <|
    .and (.col .table V.a V.A) <| .and (.col .table V.b V.B) <|
    .and (liftTest V.n V.lo V.lower) <| .and (liftTest V.m V.hi V.upper) <|
    .witness V.k V.A V.B V.n V.m V.lower V.upper out
def chosenTest : Test :=
  .and (candTest V.out) <| .all .alt <| .imp (.small V.alt V.out) (.neg (candTest V.alt))

private theorem lift_read (e : Values M) (n vec word : V)
    (hn : n ≠ .ix ∧ n ≠ .sym) (hv : vec ≠ .ix ∧ vec ≠ .sym)
    (hw : word ≠ .ix ∧ word ≠ .sym ∧ word ≠ .actual) :
    (liftTest n vec word).holds e ↔ Lift (e.p .table) (e.n n) (e.n vec) (e.n word) := by
  simp only [liftTest,allInputs,Test.holds,T.val,Values.atVar,if_pos,reduceCtorEq,if_false,hn.1,hn.2,hv.1,hv.2,hw.1,hw.2.1,hw.2.2,Lift,and_imp]

private theorem cand_read (e : Values M) (out : V)
    (fresh : out ≠ .A ∧ out ≠ .B ∧ out ≠ .lower ∧ out ≠ .upper) :
    (candTest out).holds e ↔ Candidate (chartOf e) (e.p .hist) (e.p .table) (reqOf e) (e.n out) := by
  simp only [candTest,Test.holds,lift_read _ .n .lo .lower (by decide) (by decide) (by decide),
    lift_read _ .m .hi .upper (by decide) (by decide) (by decide),
    T.val,Values.atVar,if_pos,reduceCtorEq,if_false,fresh.1,fresh.2.1,fresh.2.2.1,fresh.2.2.2]
  rfl

theorem chosen_read (e : Values M) :
    chosenTest.holds e ↔ Chosen (chartOf e) (e.p .hist) (e.p .table) (reqOf e) (e.n .out) := by
  simp only [chosenTest,Test.holds,cand_read _ .out (by decide),cand_read _ .alt (by decide),T.val,Values.atVar,reduceCtorEq,if_true,if_false]
  rfl

theorem least (hM : Theory.Models M Z2) {W : Code M} {E D : Real M} {r : Req (M := M)}
    (some : ∃ v, Candidate W E D r v) : ∃ v, Chosen W E D r v := by
  obtain ⟨G,g⟩ := CertificateInterpretation.realOf hM (candTest V.out) (env W E D r) .out
  have read v : member v G ↔ Candidate W E D r v := (g v).trans (cand_read _ _ (by decide))
  obtain ⟨v,vc⟩ := some
  obtain ⟨l,lh,lmin⟩ := FirstGap.leastNumber hM G ⟨v,(read v).mpr vc⟩
  exact ⟨l,(read l).mp lh,fun t small tc => lmin t small ((read t).mpr tc)⟩

def withRequest (p : Test) : Test :=
  .ex .k <| .ex .a <| .ex .b <| .ex .n <| .ex .m <| .ex .lo <| .ex .hi p

def bindReq (e : Values M) (r : Req (M := M)) : Values M :=
  ((((((e.atVar .k r.row).atVar .a r.lowerBound).atVar .b r.upperBound).atVar .n r.lowerWidth).atVar
    .m r.upperWidth).atVar .lo r.lowerWord).atVar .hi r.upperWord

theorem bind_read (e : Values M) (p : Test) : (withRequest p).holds e ↔ ∃ r : Req (M := M), p.holds (bindReq e r) :=
  ⟨fun ⟨k,a,b,n,m,l,h,t⟩ => ⟨⟨k,a,b,n,m,l,h⟩,t⟩,fun ⟨r,t⟩ => ⟨r.row,r.lowerBound,r.upperBound,r.lowerWidth,r.upperWidth,r.lowerWord,r.upperWord,t⟩⟩

theorem safe_read (e : Values M) : (safeTest V.x).holds e ↔ Safe (reqOf e) (e.n .x) := Iff.rfl

def Raw (W : Code M) (E : Real M) (w f b x y : Num M) (D : Real M) :=
  (x=zero M ∧ y=b) ∨ (∃ i, x=col i ∧ below i w ∧ EntryValue f i y) ∨
  ∃ (r : Req (M := M)) (j : Num M), x=image r j ∧ below j r.upperWidth ∧ Safe r x ∧
    ∃ v, Chosen W E D r v ∧ EntryValue v j y

private def decideValue : Test :=
  .ex .x <| .ex .y <| .and (.eq V.addr (.pair V.x V.y)) <|
  .or (.and (.eq V.x .zero) (.eq V.y V.base)) <|
  .or (.ex .ix <| .and (.eq V.x (T.col V.ix)) <| .and (.small V.ix V.width) (.entry V.word V.ix V.y)) <|
    withRequest <| .ex .j <| .and (.eq V.x (T.image T.request V.j)) <| .and (.small V.j V.m) <|
      .and (safeTest V.x) <| .ex .out <| .and chosenTest (.entry V.out V.j V.y)

private theorem value_read (hM : Theory.Models M Z2) (e : Values M) (x y : Num M) (D : Real M) :
    decideValue.holds ((e.atSet .table D).atVar .addr (pair x y)) ↔
      Raw (chartOf e) (e.p .hist) (e.n .width) (e.n .word) (e.n .base) x y D := by
  simp only [decideValue,Test.holds,bind_read,safe_read,chosen_read,T.val]
  constructor
  · rintro ⟨i,j,eq,what⟩
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM (show pair x y = pair i j from eq)
    exact what
  · intro h; exact ⟨x,y,rfl,h⟩

private theorem congrCandidate {W : Code M} {E D K : Real M} {r : Req (M := M)} {x : Num M}
    (safe : Safe r x) (eq : ∀ i, below i x → ∀ u, column D i u ↔ column K i u) (v : Num M) :
    Candidate W E D r v ↔ Candidate W E K r v := by
  have congrL {w vec f : Num M} (sm : ∀ i z, below i w ∧ Beta vec i z → below z x) :
      Lift D w vec f ↔ Lift K w vec f := by
    unfold Lift
    apply and_congr_right; intro _
    exact forall_congr' fun i => forall_congr' fun z => imp_congr_right fun hi => imp_congr_right fun vz =>
      forall_congr' fun u => iff_congr Iff.rfl (eq z (sm i z ⟨hi,vz⟩) u)
  exact exists_congr fun A => exists_congr fun B => exists_congr fun l => exists_congr fun u =>
    and_congr (eq _ safe.1 _) <| and_congr (eq _ safe.2.1 _) <|
    and_congr (congrL safe.2.2.1) (and_congr (congrL safe.2.2.2) Iff.rfl)

theorem valuation (hM : Theory.Models M Z2) (W : Code M) (E : Real M) (w f b : Num M) :
    ∃ D : Real M, ∀ x y, column D x y ↔ Raw W E w f b x y D := by
  let e : Values M := ⟨fun i => match i with | .width => w | .word => f | _ => b,
    fun p => match p with | .field => W.field | .order => W.order | _ => E⟩
  apply CertificateInterpretation.graphRecursion hM e decideValue _ (value_read hM e)
  intro x y D K same
  apply or_congr Iff.rfl (or_congr Iff.rfl _)
  apply exists_congr; intro r
  apply exists_congr; intro j
  apply and_congr_right; intro _
  apply and_congr_right; intro _
  apply and_congr_right; intro safe
  apply exists_congr; intro v
  apply and_congr _ Iff.rfl
  exact and_congr (congrCandidate safe same v) (forall_congr' fun u => imp_congr_right fun _ => not_congr (congrCandidate safe same u))
end Z2BM4.CertificateValuation
