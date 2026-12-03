import Z2BM4.Converse.DiagramHull

/-! The complete positive diagram of an internally finite tuple. Its
numerical key demands all the true atomic facts of the original tuple. -/
namespace Z2BM4.TupleDiagram
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real below column pair)
open CodedLeastTuple (Label pushLabel)
open OrdinalChart (Code)
open PositiveDiagram (Predicates)
open FiniteDiagramCode (Reads)
universe u
variable {M : Structure.{0,0,0,u} sig}

abbrev Addr (t : Real M) (i a : Num M) :=
  column t (DiagramColumns.succ (DiagramColumns.succ (DiagramColumns.zero M))) (pair i a)

def Complete (t : Real M) (w : Num M) := ∀ i, below i w → ∃ A a, Label t i A a

inductive Symbol (h : Nat) | order | row (k : Fin h) | top (k : Fin h)

def trueAt (P : Predicates h F) (η : Env M [] F) (A : Code M) (a b : Num M) : Symbol h → Prop
  | .order => A.lt a b
  | .row k => (P.row k).satisfies ((pushLabel η A a).pushBound (sort := N) b)
  | .top k => (P.top k).satisfies (pushLabel η A a)

def Fact (P : Predicates h F) (η : Env M [] F) (t : Real M) (s : Symbol h) (i j : Num M) :=
  ∃ A a b, Label t i A a ∧ Addr t j b ∧ trueAt P η A a b s

theorem fact_read (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F)
    {t : Real M} {i j a b : Num M} {A B : Code M} (hi : Label t i A a) (hj : Label t j B b)
    (s : Symbol h) : Fact P η t s i j ↔ trueAt P η A a b s := by
  refine ⟨?_,fun yes => ⟨A,a,b,hi,hj.addressBits,yes⟩⟩
  rintro ⟨A',a',b',ha,hb,f⟩
  obtain ⟨rfl,rfl⟩ := hi.determined hM ha
  obtain rfl := hj.unique _ hb
  exact f

private abbrev fv {B F : SortContext sig} {s} (v : Variable F s) : Term sig B F s := .fvar v
private abbrev bv {B F : SortContext sig} {s} (v : Variable B s) : Term sig B F s := .bvar v
private abbrev frame : SortContext sig := [N,N,S,S]
private abbrev b : NT frame G := bv .here
private abbrev a : NT frame G := bv (.there .here)
private abbrev o : ST frame G := bv (.there (.there .here))
private abbrev f : ST frame G := bv (.there (.there (.there .here)))

private def test (P : Predicates h F) : Symbol h → Formula sig frame F
  | .order => OrdinalChart.ltAt f o a b
  | .row k => P.row k
  | .top k => (P.top k).rename (Renaming.weakenBound (σ := sig) (bound := [N,S,S]) (free := F) N)

private def factAt (P : Predicates h F) (s : Symbol h) (ρ : VariableRenaming F G)
    (u : ST [] G) (i j : NT [] G) : OpenFormula sig G :=
  CodedLeastTuple.withLabel u i <| .existsE N <| .conj
    (CodedLeastTuple.address ((CodedLeastTuple.liftLabel u).weakenBound N)
      ((CodedLeastTuple.liftLabel j).weakenBound N) b)
    ((test P s).rename (.free ρ))

private theorem at_read (P : Predicates h F) (s : Symbol h) (ρ : VariableRenaming F G)
    (u : ST [] G) (i j : NT [] G) (e : Env M [] G) :
    (factAt P s ρ u i j).satisfies e ↔ Fact P (LeastRealization.params e ρ) (u.eval e) s (i.eval e) (j.eval e) := by
  simp only [factAt,CodedLeastTuple.withLabel_read,Formula.satisfies,CodedLeastTuple.address_read,
    CodedLeastTuple.liftLabel,pushLabel,Term.eval_weakenBound,Formula.satisfies_rename]
  change (∃ A a, Label _ _ A a ∧ ∃ b, Addr _ _ b ∧ _) ↔ _
  have eq (A : Code M) (a b : Num M) :
      (((pushLabel e A a).pushBound (sort := N) b).pullbackRenaming (.free ρ)) =
        (pushLabel (LeastRealization.params e ρ) A a).pushBound (sort := N) b := by
    apply Env.ext
    · intro _ v; repeat' (first | rfl | cases ‹Variable _ _›)
    · intro _ v; rfl
  have ok (A : Code M) (a b : Num M) :
      (test P s).satisfies (((pushLabel e A a).pushBound (sort := N) b).pullbackRenaming (.free ρ)) ↔
        trueAt P (LeastRealization.params e ρ) A a b s := by
    rw [eq]
    cases s with
    | order => exact OrdinalChart.lt_read _ _ _ _ _
    | row => rfl
    | top k =>
      unfold test trueAt
      rw [Formula.satisfies_rename]
      apply Iff.of_eq; apply congrArg (fun e => (P.top k).satisfies e)
      apply Env.ext <;> intro _ v <;> rfl
  exact ⟨fun ⟨A,a,ha,b,hb,t⟩ => ⟨A,a,b,ha,hb,(ok A a b).mp t⟩,
    fun ⟨A,a,b,ha,hb,t⟩ => ⟨A,a,ha,b,hb,(ok A a b).mpr t⟩⟩

/-- Numerical masks for the full atomic diagram, with no external enumeration
of the internal indices. -/
theorem encode (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F) (u : Real M) (w : Num M) :
    ∃ (ord : Num M) (r t : Fin h → Num M),
      (∀ i j, below i w → below j w → (Reads ord (pair i j) ↔ Fact P η u .order i j)) ∧
      (∀ k i j, below i w → below j w → (Reads (r k) (pair i j) ↔ Fact P η u (.row k) i j)) ∧
      (∀ k i, below i w → (Reads (t k) i ↔ Fact P η u (.top k) i i)) := by
  let e := η.pushFree (sort := S) u
  let ρ : VariableRenaming F (N::N::S::F) := fun v => .there (.there (.there v))
  let σ : VariableRenaming F (N::S::F) := fun v => .there (.there v)
  let binary (s : Symbol h) := factAt P s ρ (fv (.there (.there .here))) (fv (.there .here)) (fv .here)
  let unary (k : Fin h) := factAt P (.top k) σ (fv (.there .here)) (fv .here) (fv .here)
  have br (s : Symbol h) (i j : Num M) : (binary s).satisfies ((e.pushFree i).pushFree j) ↔ Fact P η u s i j := by
    apply (at_read ..).trans
    have original : LeastRealization.params ((e.pushFree i).pushFree j) ρ = η :=
      Env.ext (fun v => nomatch v) (fun _ => rfl)
    exact original ▸ Iff.rfl
  have ur (k : Fin h) (i : Num M) : (unary k).satisfies (e.pushFree i) ↔ Fact P η u (.top k) i i := by
    apply (at_read ..).trans
    have original : LeastRealization.params (e.pushFree i) σ = η :=
      Env.ext (fun v => nomatch v) (fun _ => rfl)
    exact original ▸ Iff.rfl
  obtain ⟨o,r,t,ho,hr,ht⟩ := PositiveDiagram.encodeMasks hM h w e (binary .order)
    (fun k => binary (.row k)) unary
  exact ⟨o,r,t,fun i j hi hj => (ho i j hi hj).trans (br _ i j),
    fun k i j hi hj => (hr k i j hi hj).trans (br _ i j),fun k i hi => (ht k i hi).trans (ur k i)⟩


def Marks (P : Predicates h F) (η : Env M [] F) (w ord : Num M) (r t : Fin h → Num M) (u : Real M) :=
  (∀ i j, below i w → below j w → Reads ord (pair i j) → Fact P η u .order i j) ∧
  (∀ k i j, below i w → below j w → Reads (r k) (pair i j) → Fact P η u (.row k) i j) ∧
  (∀ k i, below i w → Reads (t k) i → Fact P η u (.top k) i i)

private theorem shape_read (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F)
    (w c ord : Num M) (r t : Fin h → Num M) (u : Real M) :
    let e := DiagramKey.assign (DiagramKey.inputs η w c) ord h r t
    PositiveDiagram.Satisfies (DiagramKey.vocabulary P) (DiagramKey.words h) e u ↔
      Complete u w ∧ Marks P η w ord r t u := by
  dsimp only
  let e := DiagramKey.assign (DiagramKey.inputs η w c) ord h r t
  obtain ⟨mo,mr,mt⟩ := DiagramKey.assigned_masks η w c ord h r t
  have mw := DiagramKey.assigned_width η w c ord h r t
  unfold PositiveDiagram.Satisfies
  simp only [mw,mo,mr,mt]
  have read := fun A a b k => DiagramKey.vocabulary_read P η w c ord r t A a b k
  constructor
  · intro sat
    have wf : Complete u w := fun i hi => by
      obtain ⟨A,a,ha,_,_⟩ := sat i hi
      exact ⟨A,a,ha⟩
    refine ⟨wf,?_,?_,?_⟩
    · intro i j hi hj bit
      obtain ⟨A,a,ha,_,pairs⟩ := sat i hi
      obtain ⟨B,b,hb⟩ := wf j hj
      exact ⟨A,a,b,ha,hb.addressBits,(pairs j hj b hb.addressBits).1 bit⟩
    · intro k i j hi hj bit
      obtain ⟨A,a,ha,_,pairs⟩ := sat i hi
      obtain ⟨B,b,hb⟩ := wf j hj
      exact ⟨A,a,b,ha,hb.addressBits,(read A a b k).1.mp ((pairs j hj b hb.addressBits).2 k bit)⟩
    · intro k i hi bit
      obtain ⟨A,a,ha,tops,_⟩ := sat i hi
      exact ⟨A,a,a,ha,ha.addressBits,(read A a a k).2.mp (tops k bit)⟩
  · rintro ⟨wf,os,rs,ts⟩ i hi
    obtain ⟨A,a,ha⟩ := wf i hi
    refine ⟨A,a,ha,fun k bit => (read A a a k).2.mpr ((fact_read hM P η ha ha _).mp (ts k i hi bit)),?_⟩
    intro j hj b hb
    obtain ⟨B,b',hb'⟩ := wf j hj
    obtain rfl := hb'.unique b hb
    exact ⟨fun bit => (fact_read hM P η ha hb' _).mp (os i j hi hj bit),
      fun k bit => (read A a _ k).1.mpr ((fact_read hM P η ha hb' _).mp (rs k i j hi hj bit))⟩

abbrev Valid (P : Predicates h F) (η : Env M [] F) (w c : Num M) (u : Real M) :=
  LeastRealization.At (CodedLeastTuple.tests .here (DiagramKey.allowed P)).valid (DiagramKey.inputs η w c) u

def Preserves (P : Predicates h F) (η : Env M [] F) (w : Num M) (u v : Real M) :=
  ∀ (s : Symbol h) i j, below i w → below j w → Fact P η u s i j → Fact P η v s i j

theorem valid_read (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F) (w c : Num M) (u : Real M) :
    Valid P η w c u ↔ Complete u w ∧ ∃ (o : Num M) (r t : Fin h → Num M),
      PositiveDiagram.key w o r t = c ∧ Marks P η w o r t u := by
  rw [Valid,CodedLeastTuple.valid_read,DiagramKey.allowed_read]
  constructor
  · rintro ⟨⟨o,r,t,eq,ok⟩,wf⟩
    exact ⟨wf,o,r,t,eq,((shape_read hM P η w c o r t u).mp ok).2⟩
  · rintro ⟨wf,o,r,t,eq,marks⟩
    exact ⟨⟨o,r,t,eq,(shape_read hM P η w c o r t u).mpr ⟨wf,marks⟩⟩,wf⟩

theorem preserves_valid (hM : Theory.Models M Z2) {P : Predicates h F} {η : Env M [] F} {w c : Num M}
    {u v : Real M} (valid : Valid P η w c u) (complete : Complete v w) (hom : Preserves P η w u v) :
    Valid P η w c v := by
  obtain ⟨_,o,r,t,eq,ho,hr,ht⟩ := (valid_read hM P η w c u).mp valid
  exact (valid_read hM P η w c v).mpr ⟨complete,o,r,t,eq,
    fun i j hi hj m => hom .order i j hi hj (ho i j hi hj m),
    fun k i j hi hj m => hom (.row k) i j hi hj (hr k i j hi hj m),
    fun k i hi m => hom (.top k) i i hi hi (ht k i hi m)⟩

/-- One numerical key recognizes precisely the complete tuples that preserve
the positive facts of the source at the specified width. -/
theorem fullKey (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F) (w : Num M)
    (u : Real M) (uc : Complete u w) :
    ∃ c, ∀ v, Valid P η w c v ↔ Complete v w ∧ Preserves P η w u v := by
  obtain ⟨o,r,t,om,rm,tm⟩ := encode hM P η u w
  refine ⟨PositiveDiagram.key w o r t,fun v => ?_⟩
  rw [valid_read hM]
  apply and_congr_right
  intro vc
  constructor
  · rintro ⟨o',r',t',eq,os,rs,ts⟩ s i j hi hj fact
    obtain ⟨_,rfl,rfl,rfl⟩ := PositiveDiagram.key_injective hM eq
    cases s with
    | order => exact os i j hi hj ((om i j hi hj).mpr fact)
    | row k => exact rs k i j hi hj ((rm k i j hi hj).mpr fact)
    | top k =>
      obtain ⟨A,a,ha⟩ := uc i hi
      obtain ⟨B,b,hb⟩ := uc j hj
      have q := (fact_read hM P η ha ha (.top k)).mpr ((fact_read hM P η ha hb (.top k)).mp fact)
      obtain ⟨C,c,hc⟩ := vc i hi
      obtain ⟨D,d,hd⟩ := vc j hj
      exact (fact_read hM P η hc hd (.top k)).mpr ((fact_read hM P η hc hc (.top k)).mp (ts k i hi ((tm k i hi).mpr q)))
  · intro hom
    exact ⟨o,r,t,rfl,fun i j hi hj bit => hom .order i j hi hj ((om i j hi hj).mp bit),
      fun k i j hi hj bit => hom (.row k) i j hi hj ((rm k i j hi hj).mp bit),
      fun k i hi bit => hom (.top k) i i hi hi ((tm k i hi).mp bit)⟩

end Z2BM4.TupleDiagram
