import Z2BM4.Converse.OrdinalChart

/-! The order on numerical names for well-order types and its first omitted
type. All minima below are minima for sets present in the ambient Henkin
model. Only one represented well-order is opened at a time. -/
namespace Z2BM4.FirstGap

open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT ST)
open DiagramColumns (Num Real member column columnAt pair pairAt)
open OrdinalChart (Code Minimum)
universe u v
variable {M : Structure.{0,0,0,u} sig} {T : Type v}

private abbrev memAt (x : NT B F) (P : ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))

private def atPair {F : SortContext sig} : Substitution sig [] (N::N::F) [N,N] (N::F) :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar (.there .here)
    | .there t => match t with
      | .here => .bvar .here
      | .there i => .fvar (.there i))

private def graphBody (φ : OpenFormula sig (N::N::F)) : OpenFormula sig (N::F) :=
  .existsE N (.existsE N (.conj (.equal (pairAt (.bvar (.there .here)) (.bvar .here)) (.fvar .here))
    (φ.substitute atPair)))

/-- Comprehension represents any one formula on a pair of numerical indices
by a graph in the model. The first free slot of φ receives x, the second y. -/
theorem graphOfFormula (hM : Theory.Models M Z2) (φ : OpenFormula sig (N::N::F)) (η : Env M [] F) :
    ∃ G : Real M, ∀ x y : Num M, column G x y ↔ φ.satisfies ((η.pushFree y).pushFree x) := by
  obtain ⟨G,g⟩ := DiagramColumns.comprehension_read (graphBody φ) (hM _ (.comprehension _)) η
  refine ⟨G,fun x y => (g (pair x y)).trans ?_⟩
  change (∃ a b : Num M, pair a b = pair x y ∧ _) ↔ _
  have envEq (a b : Num M) :
      (((η.pushFree (sort := N) (pair x y)).pushBound (sort := N) a).pushBound (sort := N) b).pullback
        atPair = (η.pushFree (sort := N) b).pushFree (sort := N) a := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v
      cases v with
      | here => rfl
      | there w => cases w <;> rfl
  simp only [Formula.satisfies_substitute,envEq]
  constructor
  · rintro ⟨a,b,eq,holds⟩
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective hM eq
    exact holds
  · exact fun holds => ⟨x,y,rfl,holds⟩

private def imageBody : OpenFormula sig [N,S,S] :=
  .existsE N (.conj (memAt (.bvar .here) (.fvar (.there .here)))
    (columnAt (.fvar (.there (.there .here))) (.fvar .here) (.bvar .here)))

private theorem preimage (hM : Theory.Models M Z2) (G P : Real M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ ∃ y, member y P ∧ column G x y := by
  exact DiagramColumns.comprehension_read imageBody (hM _ (.comprehension _))
    (((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := S) P)

private def dropsBody : OpenFormula sig [N,S,S] :=
  .existsE N (.conj (columnAt (.fvar (.there .here)) (.fvar .here) (.bvar .here))
    (columnAt (.fvar (.there (.there .here))) (.bvar .here) (.fvar .here)))

/-- A total internal relation cannot strictly preserve an order with the
internal minimum property and have its entire image below one point. The
relation may be multivalued. Its graph, not a choice function, is used. -/
theorem noBoundedSelfEmbedding (hM : Theory.Models M Z2) (A : Code M) (wf : Minimum A)
    (G : Real M) (p : Num M) (hp : member p A.field)
    (total : ∀ x, member x A.field → ∃ y, column G x y)
    (bounded : ∀ x y, member x A.field → column G x y → A.lt y p)
    (strict : ∀ {x z y w}, A.lt x z → column G x y → column G z w → A.lt y w) : False := by
  obtain ⟨P,hP⟩ := DiagramColumns.comprehension_read dropsBody (hM _ (.comprehension _))
    (((Env.empty (M := M)).pushFree (sort := S) A.order).pushFree (sort := S) G)
  have drop x : member x P ↔ ∃ y, column G x y ∧ column A.order y x := hP x
  obtain ⟨y,hy⟩ := total p hp
  obtain ⟨x,hx,px,least⟩ := wf P ⟨p,hp,(drop p).mpr ⟨y,hy,(bounded _ _ hp hy).2.2⟩⟩
  obtain ⟨v,hv,vx⟩ := (drop _).mp px
  have vf := (bounded x v hx hv).1
  have below : A.lt v x := ⟨vf,hx,vx⟩
  obtain ⟨w,hw⟩ := total v vf
  exact least v below ((drop v).mpr ⟨w,hw,(strict below hw hv).2.2⟩)

/-- The names can denote types by a relation. Order comparisons on its field
must agree with comparisons of the denoted types. -/
structure Names (M : Structure.{0,0,0,u} sig) (T : Type v) (lt : T → T → Prop) where
  order : Code M
  denotes : Num M → T → Prop
  total : ∀ i, member i order.field → ∃ t, denotes i t
  compare : ∀ {i j t s}, member i order.field → member j order.field →
    denotes i t → denotes j s → (order.lt i j ↔ lt t s)

def Names.named {lt : T → T → Prop} (A : Names M T lt) (t : T) : Prop :=
  ∃ i, member i A.order.field ∧ A.denotes i t

private def boundedEmptyBody : OpenFormula sig [N,S] :=
  .forallE N (.imp (DiagramColumns.belowAt (.bvar .here) (.fvar .here))
    (.neg (memAt (.bvar .here) (.fvar (.there .here)))))

/-- Least numerical witnesses exist for each represented subset of the
model's own number domain. -/
theorem leastNumber (hM : Theory.Models M Z2) (P : Real M) (inh : ∃ i, member i P) :
    ∃ i, member i P ∧ ∀ j, DiagramColumns.below j i → ¬member j P := by
  classical
  apply Classical.byContradiction
  intro none
  let η := (Env.empty (M := M)).pushFree (sort := S) P
  let EmptyBelow (i : Num M) := ∀ j, DiagramColumns.below j i → ¬member j P
  have read i : boundedEmptyBody.satisfies (η.pushFree i) ↔ EmptyBelow i := by
    simp only [boundedEmptyBody, Formula.satisfies, DiagramColumns.below_read]
    rfl
  have ind := DiagramColumns.inductionOnFormula hM boundedEmptyBody η EmptyBelow read
    (fun j hj => (DiagramColumns.below_zero hM j hj).elim) (by
      intro i ih j hj
      rcases (DiagramColumns.below_succ hM j i).mp hj with earlier | rfl
      · exact ih j earlier
      · exact fun yes => none ⟨_,yes,ih⟩)
  obtain ⟨i,yes⟩ := inh
  exact none ⟨i,yes,ind i⟩

private def canonicalBody : OpenFormula sig [N,S] :=
  let n : NT [] [N,S] := .fvar .here
  let E : ST [] [N,S] := .fvar (.there .here)
  .conj (columnAt E n n) (.forallE N (.imp (DiagramColumns.belowAt (.bvar .here) (n.weakenBound N))
    (.neg (columnAt (E.weakenBound N) (.bvar .here) (n.weakenBound N)))))

/-- Canonicalize a raw numerical naming relation, given graphs of type
equality and strict comparison. Names are unique in type only: there is
no extra parameter selecting an order-code representative. -/
theorem canonicalNames (hM : Theory.Models M Z2) {lt : T → T → Prop}
    (raw : Num M → T → Prop) (unique : ∀ {n s t}, raw n s → raw n t → s = t)
    (same less : Real M)
    (same_iff : ∀ i j, column same i j ↔ ∃ t, raw i t ∧ raw j t)
    (less_iff : ∀ {i j s t}, raw i s → raw j t → (column less i j ↔ lt s t)) :
    ∃ A : Names M T lt, A.denotes = raw ∧
      (∀ t, A.named t ↔ ∃ n, raw n t) ∧
      (∀ i j t, member i A.order.field → member j A.order.field → raw i t → raw j t → i = j) ∧
      ∀ i, member i A.order.field ↔ column same i i ∧
        ∀ j, DiagramColumns.below j i → ¬column same j i := by
  let η := (Env.empty (M := M)).pushFree (sort := S) same
  obtain ⟨D,hD⟩ := DiagramColumns.comprehension_read canonicalBody (hM _ (.comprehension _)) η
  have canonical i : member i D ↔ column same i i ∧
      ∀ j, DiagramColumns.below j i → ¬column same j i := by
    apply (hD i).trans
    simp only [canonicalBody, Formula.satisfies, DiagramColumns.column_read, DiagramColumns.below_read,
      Term.eval_weakenBound]
    rfl
  let A : Names M T lt := {
    order := ⟨D,less⟩
    denotes := raw
    total := fun i hi => by
      obtain ⟨t,ht,_⟩ := (same_iff i i).mp ((canonical i).mp hi).1
      exact ⟨t,ht⟩
    compare := fun hi hj hs ht => ⟨fun e => (less_iff hs ht).mp e.2.2,
      fun e => ⟨hi,hj,(less_iff hs ht).mpr e⟩⟩ }
  have separates (i j : Num M) (t : T) (hi : member i D) (hj : member j D)
      (ri : raw i t) (rj : raw j t) : i = j := by
    rcases DiagramPairing.below_trichotomy hM i j with less | same | greater
    · exact (((canonical j).mp hj).2 i less ((same_iff i j).mpr ⟨t,ri,rj⟩)).elim
    · exact same
    · exact (((canonical i).mp hi).2 j greater ((same_iff j i).mpr ⟨t,rj,ri⟩)).elim
  refine ⟨A,rfl,?_,separates,canonical⟩
  intro t
  constructor
  · rintro ⟨n,_,rn⟩; exact ⟨n,rn⟩
  · rintro ⟨n,rn⟩
    let φ : OpenFormula sig [N,N,S] := columnAt (.fvar (.there (.there .here))) (.fvar .here) (.fvar (.there .here))
    obtain ⟨P,p⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension _)) (η.pushFree n)
    have cls j : member j P ↔ column same j n := p j
    obtain ⟨k,pk,min⟩ := leastNumber hM P ⟨n,(cls n).mpr ((same_iff n n).mpr ⟨t,rn,rn⟩)⟩
    obtain ⟨s,ks,ns⟩ := (same_iff k n).mp ((cls k).mp pk)
    have kt : raw k t := unique ns rn ▸ ks
    refine ⟨k,(canonical k).mpr ⟨(same_iff k k).mpr ⟨t,kt,kt⟩,?_⟩,kt⟩
    intro j jk eq
    obtain ⟨u,ju,ku⟩ := (same_iff j k).mp eq
    exact min j jk ((cls j).mpr ((same_iff j n).mpr ⟨t,unique ku kt ▸ ju,rn⟩))

/-- In one well-order code, each point gives its strict initial-segment type.
Every type below the type of the whole code occurs at a position. -/
structure Positions (W : Code M) (lt : T → T → Prop) (top : T) where
  initial : Num M → T
  below : ∀ i, member i W.field → lt (initial i) top
  covers : ∀ t, lt t top → ∃ i, member i W.field ∧ initial i = t
  compare : ∀ {i j}, member i W.field → member j W.field →
    (W.lt i j ↔ lt (initial i) (initial j))

/-- G(i,n) tests whether the type of the initial segment at i has name n.
One such graph at a time suffices. -/
def Matches {lt : T → T → Prop} {top : T} {W : Code M} (A : Names M T lt)
    (C : Positions W lt top) (G : Real M) : Prop :=
  ∀ i, member i W.field → ∀ n, column G i n ↔ member n A.order.field ∧ A.denotes n (C.initial i)

theorem matchesOfFormula {lt : T → T → Prop} {top : T} {W : Code M} (hM : Theory.Models M Z2)
    (A : Names M T lt) (C : Positions W lt top)
    (φ : OpenFormula sig (N::N::F)) (η : Env M [] F)
    (reads : ∀ i n : Num M, member i W.field →
      (φ.satisfies ((η.pushFree n).pushFree i) ↔ member n A.order.field ∧ A.denotes n (C.initial i))) :
    ∃ G, Matches A C G := by
  obtain ⟨G,g⟩ := graphOfFormula hM φ η
  exact ⟨G,fun i hi n => (g _ _).trans (reads i n hi)⟩

/-- For any nonempty internal set of names, localize below the type of one
member p. Comprehension on that representative collects the positions which
name members of the given set. -/
theorem namesWellFounded {lt : T → T → Prop} (hM : Theory.Models M Z2) (A : Names M T lt)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z)
    (localChart : ∀ t, A.named t → ∃ (W : Code M) (C : Positions W lt t) (G : Real M),
      Minimum W ∧ Matches A C G) : Minimum A.order := by
  classical
  intro P inhabited
  obtain ⟨p,pf,hp⟩ := inhabited
  obtain ⟨t,pt⟩ := A.total p pf
  obtain ⟨W,C,G,wf,matchAt⟩ := localChart t ⟨p,pf,pt⟩
  obtain ⟨Q,hQ⟩ := preimage hM G P
  by_cases hit : ∃ i, member i W.field ∧ member i Q
  · obtain ⟨i,hi,qi,least⟩ := wf Q hit
    obtain ⟨q,pq,gq⟩ := (hQ i).mp qi
    obtain ⟨qf,qt⟩ := (matchAt i hi q).mp gq
    refine ⟨q,qf,pq,?_⟩
    intro r eq pr
    obtain ⟨s,rs⟩ := A.total r eq.1
    have si := (A.compare eq.1 qf rs qt).mp eq
    obtain ⟨j,hj,rfl⟩ := C.covers s (trans si (C.below i hi))
    exact least j ((C.compare hj hi).mpr si)
      ((hQ j).mpr ⟨r,pr,(matchAt j hj r).mpr ⟨eq.1,rs⟩⟩)
  · refine ⟨p,pf,hp,?_⟩
    intro r eq pr
    obtain ⟨s,rs⟩ := A.total r eq.1
    obtain ⟨j,hj,rfl⟩ := C.covers s ((A.compare eq.1 pf rs pt).mp eq)
    exact hit ⟨j,hj,(hQ j).mpr ⟨r,pr,(matchAt j hj r).mpr ⟨eq.1,rs⟩⟩⟩

private def omittedBody : OpenFormula sig [N,S] :=
  .neg (.existsE N (columnAt (.fvar (.there .here)) (.fvar .here) (.bvar .here)))

/-- If λ is the type of the order on names, either λ is the first omitted
type, or its first omitted strict initial segment is witnessed by an actual
index. In both cases every strictly smaller type has a name. -/
theorem firstGap {lt : T → T → Prop} (hM : Theory.Models M Z2) (A : Names M T lt)
    (wf : Minimum A.order) (top : T) (C : Positions A.order lt top)
    (trans : ∀ {x y z}, lt x y → lt y z → lt x z) (G : Real M) (matchAt : Matches A C G) :
    (¬A.named top ∧ ∀ s, lt s top → A.named s) ∨
    (∃ i, member i A.order.field ∧ ¬A.named (C.initial i) ∧ ∀ s, lt s (C.initial i) → A.named s) := by
  classical
  obtain ⟨P,hP⟩ := DiagramColumns.comprehension_read omittedBody (hM _ (.comprehension _))
    ((Env.empty (M := M)).pushFree (sort := S) G)
  have read i (hi : member i A.order.field) : member i P ↔ ¬A.named (C.initial i) := by
    apply (hP i).trans
    change (¬∃ n, column G i n) ↔ ¬A.named (C.initial i)
    exact not_congr (exists_congr (matchAt i hi))
  by_cases hit : ∃ i, member i A.order.field ∧ member i P
  · obtain ⟨i,hi,om,least⟩ := wf P hit
    refine .inr ⟨i,hi,(read i hi).mp om,?_⟩
    intro s si
    obtain ⟨j,hj,rfl⟩ := C.covers s (trans si (C.below i hi))
    exact Classical.byContradiction (fun missing =>
      least j ((C.compare hj hi).mpr si) ((read j hj).mpr missing))
  · have named i (hi : member i A.order.field) : A.named (C.initial i) :=
      Classical.byContradiction (fun missing => hit ⟨i,hi,(read i hi).mpr missing⟩)
    refine .inl ⟨?_,?_⟩
    · rintro ⟨p,pf,pt⟩
      apply noBoundedSelfEmbedding hM A.order wf G p pf
      · intro i hi
        obtain ⟨n,hn,ht⟩ := named i hi
        exact ⟨n,(matchAt i hi n).mpr ⟨hn,ht⟩⟩
      · intro i n hi gi
        obtain ⟨nf,nt⟩ := (matchAt i hi n).mp gi
        exact (A.compare nf pf nt pt).mpr (C.below i hi)
      · intro i j n m ij gi gj
        obtain ⟨nf,nt⟩ := (matchAt i ij.1 n).mp gi
        obtain ⟨mf,mt⟩ := (matchAt j ij.2.1 m).mp gj
        exact (A.compare nf mf nt mt).mpr ((C.compare ij.1 ij.2.1).mp ij)
    · intro s st
      obtain ⟨i,hi,rfl⟩ := C.covers s st
      exact named i hi

/-- Above a first missing type, either no named type remains or the name
order has a first one. Below that endpoint the named types are exactly
the strict predecessors of the gap. -/
theorem nextNamed {lt : T → T → Prop} (hM : Theory.Models M Z2) (A : Names M T lt)
    (wf : Minimum A.order) (a : T) (missing : ¬A.named a)
    (before : ∀ t, lt t a → A.named t) (tri : ∀ s t, lt s t ∨ s = t ∨ lt t s)
    (φ : OpenFormula sig (N::F)) (η : Env M [] F)
    (reads : ∀ i t, member i A.order.field → A.denotes i t →
      (φ.satisfies (η.pushFree i) ↔ lt a t)) :
    (∀ t, A.named t ↔ lt t a) ∨
      ∃ b, A.named b ∧ lt a b ∧ ∀ t, lt t b → (A.named t ↔ lt t a) := by
  classical
  obtain ⟨P,hP⟩ := DiagramColumns.comprehension_read φ (hM _ (.comprehension _)) η
  by_cases hit : ∃ i, member i A.order.field ∧ member i P
  · obtain ⟨i,hi,pi,least⟩ := wf P hit
    obtain ⟨b,ib⟩ := A.total i hi
    refine .inr ⟨b,⟨i,hi,ib⟩,((hP i).trans (reads i b hi ib)).mp pi,?_⟩
    intro t tb
    refine ⟨?_,before t⟩
    rintro ⟨j,hj,jt⟩
    rcases tri t a with ta | rfl | atype
    · exact ta
    · exact (missing ⟨j,hj,jt⟩).elim
    · exact (least j ((A.compare hj hi jt ib).mpr tb)
        (((hP j).trans (reads j t hj jt)).mpr atype)).elim
  · refine .inl (fun t => ⟨?_,before t⟩)
    rintro ⟨j,hj,jt⟩
    rcases tri t a with ta | rfl | atype
    · exact ta
    · exact (missing ⟨j,hj,jt⟩).elim
    · exact (hit ⟨j,hj,((hP j).trans (reads j t hj jt)).mpr atype⟩).elim

end Z2BM4.FirstGap
