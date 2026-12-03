import Z2BM4.Converse.DiagramFormula

/-! Finite joins and masks in the native two-sorted language. All lengths belong
to the number sort of the ambient model. Packing uses closure under appending
a tagged column. Restricting an arbitrary mask uses only singleton adjunction. -/
namespace Z2BM4.DiagramColumns

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open Z2BM4.DiagramFormula (N S NT)

universe u
variable {M : Structure.{0,0,0,u} sig}
abbrev Num (M : Structure.{0,0,0,u} sig) := M.Carrier N
abbrev Real (M : Structure.{0,0,0,u} sig) := M.Carrier S

private def plus (x y : Num M) : Num M := M.funcInterp .add (.cons x (.cons y .nil))
private def times (x y : Num M) : Num M := M.funcInterp .mul (.cons x (.cons y .nil))
def zero (M : Structure.{0,0,0,u} sig) : Num M := M.funcInterp .zero .nil
def succ (x : Num M) : Num M := M.funcInterp .succ (.cons x .nil)
def below (i j : Num M) := ∃ d, plus i (succ d) = j
def pair (i x : Num M) : Num M := plus (times (plus i x) (plus i x)) i
def member (x : Num M) (Z : Real M) := M.relInterp () (.cons x (.cons Z .nil))
def column (B : Real M) (i x : Num M) := member (pair i x) B

def sameColumn (A : Real M) (k : Num M) (Z : Real M) (i : Num M) :=
  ∀ x, column A k x ↔ column Z i x

def isPrefix (A : Real M) (k : Num M) (Z : Real M) (n : Num M) :=
  ∀ x, column A k x ↔ ∃ i u, below i n ∧ x = pair i u ∧ column Z i u

/-- Membership at a retained pair of coordinates agrees with the original tuple. -/
theorem prefix_column {A Z : Real M} {k n i : Num M} (hk : isPrefix A k Z n)
    (hi : below i n) (u : Num M) : column A k (pair i u) ↔ column Z i u := by
  constructor
  · intro h
    obtain ⟨j,v,_,eq,hv⟩ := (hk _).mp h
    change member (pair i u) Z
    exact eq.symm ▸ hv
  · exact fun h => (hk _).mpr ⟨i,u,hi,rfl,h⟩

private abbrev lift {B F : SortContext sig} {s} (t : Term sig B F s) := t.weakenBound N
private abbrev last {B F : SortContext sig} : NT (N::B) F := .bvar .here
private abbrev prev {B F : SortContext sig} : NT (N::N::B) F := .bvar (.there .here)
private abbrev addAt (x y : NT B F) : NT B F := Term.app (σ := sig) Func.add (.cons x (.cons y .nil))
private abbrev mulAt (x y : NT B F) : NT B F := Term.app (σ := sig) Func.mul (.cons x (.cons y .nil))
private abbrev succAt (x : NT B F) : NT B F := Term.app (σ := sig) Func.succ (.cons x .nil)
def belowAt (x y : NT B F) : Formula sig B F :=
  .existsE N (.equal (addAt (lift x) (succAt last)) (lift y))
def pairAt (i x : NT B F) : NT B F := addAt (mulAt (addAt i x) (addAt i x)) i
def columnAt (A : DiagramFormula.ST B F) (i x : NT B F) : Formula sig B F :=
  .rel () (.cons (pairAt i x) (.cons A .nil))

theorem column_read (η : Env M B F) (A : DiagramFormula.ST B F) (i x : NT B F) :
    (columnAt A i x).satisfies η ↔ column (A.eval η) (i.eval η) (x.eval η) := Iff.rfl

theorem below_read (η : Env M B F) (i n : NT B F) :
    (belowAt i n).satisfies η ↔ below (i.eval η) (n.eval η) := by
  simp only [belowAt,Formula.satisfies, addAt,succAt, last,Term.eval,Arguments.eval, lift,Term.eval_weakenBound]
  rfl

private def sameAt (A : DiagramFormula.ST B F) (k : NT B F) (Z : DiagramFormula.ST B F) (i : NT B F) : Formula sig B F :=
  .forallE N (.iff (columnAt (lift A) (lift k) last) (columnAt (lift Z) (lift i) last))

private theorem same_read (η : Env M B F) (A : DiagramFormula.ST B F) (k : NT B F) (Z : DiagramFormula.ST B F) (i : NT B F) :
    (sameAt A k Z i).satisfies η ↔ sameColumn (A.eval η) (k.eval η) (Z.eval η) (i.eval η) := by
  simp only [sameAt,Formula.satisfies,column_read,lift,Term.eval_weakenBound]
  rfl

private def inPrefixAt (Z : DiagramFormula.ST B F) (n x : NT B F) : Formula sig B F :=
  .existsE N (.existsE N (.conj (belowAt prev (lift (lift n)))
    (.conj (.equal (lift (lift x)) (pairAt prev last)) (columnAt (lift (lift Z)) prev last))))

private theorem inPrefix_read (η : Env M B F) (Z : DiagramFormula.ST B F) (n x : NT B F) :
    (inPrefixAt Z n x).satisfies η ↔ ∃ i u, below i (n.eval η) ∧ x.eval η = pair i u ∧ column (Z.eval η) i u := by
  simp only [inPrefixAt,Formula.satisfies,below_read,column_read,lift,Term.eval_weakenBound]
  rfl

def prefixAt (A : DiagramFormula.ST B F) (k : NT B F) (Z : DiagramFormula.ST B F) (n : NT B F) : Formula sig B F :=
  .forallE N (.iff (columnAt (lift A) (lift k) last) (inPrefixAt (lift Z) (lift n) last))

theorem prefix_read (η : Env M B F) (A : DiagramFormula.ST B F) (k : NT B F) (Z : DiagramFormula.ST B F) (n : NT B F) :
    (prefixAt A k Z n).satisfies η ↔ isPrefix (A.eval η) (k.eval η) (Z.eval η) (n.eval η) := by
  simp only [prefixAt,Formula.satisfies,column_read,inPrefix_read,lift,Term.eval_weakenBound]
  rfl

def supplied (A Z : Real M) (n : Num M) := ∀ i, below i n → ∃ k, sameColumn A k Z i

private def suppliedAt (A Z : DiagramFormula.ST B F) (n : NT B F) : Formula sig B F :=
  .forallE N (.imp (belowAt last (lift n)) (.existsE N (sameAt (lift (lift A)) last (lift (lift Z)) prev)))

private theorem supplied_read (η : Env M B F) (A Z : DiagramFormula.ST B F) (n : NT B F) :
    (suppliedAt A Z n).satisfies η ↔ supplied (A.eval η) (Z.eval η) (n.eval η) := by
  simp only [suppliedAt,Formula.satisfies,below_read,same_read,lift,Term.eval_weakenBound]
  rfl

/-- Induction is applied to this arithmetical predicate with A and Z free. -/
def packingFormula : OpenFormula sig [N,S,S] :=
  let n : NT [] [N,S,S] := .fvar .here
  let A : DiagramFormula.ST [] [N,S,S] := .fvar (.there .here)
  let Z : DiagramFormula.ST [] [N,S,S] := .fvar (.there (.there .here))
  .imp (suppliedAt A Z n) (.existsE N (prefixAt (lift A) last (lift Z) (lift n)))

theorem packing_arithmetic : DiagramFormula.numberQuantifiers packingFormula = true := rfl

private def params (A Z : Real M) : Env M [] [S,S] :=
  ((Env.empty (M := M)).pushFree (sort := S) Z).pushFree (sort := S) A

private theorem packing_read (A Z : Real M) (n : Num M) :
    packingFormula.satisfies ((params A Z).pushFree n) ↔ (supplied A Z n → ∃ k, isPrefix A k Z n) := by
  simp only [packingFormula,Formula.satisfies,supplied_read,prefix_read,lift,Term.eval_weakenBound]
  rfl

theorem below_zero (hM : Theory.Models M Z2) (i : Num M) : ¬below i (zero M) := by
  have hn : ∀ x : Num M, succ x ≠ zero M := hM _ .nonzero
  have hs : ∀ x y : Num M, plus x (succ y) = succ (plus x y) := hM _ .addSucc
  rintro ⟨d,hd⟩
  exact hn _ ((hs i d).symm.trans hd)

theorem below_succ (hM : Theory.Models M Z2) (i j : Num M) :
    below i (succ j) ↔ below i j ∨ i = j := by
  have hinj : ∀ x y : Num M, succ x = succ y → x = y := hM _ .injective
  have hp : ∀ x : Num M, x = zero M ∨ ∃ y, x = succ y := hM _ .predecessor
  have h0 : ∀ x : Num M, plus x (zero M) = x := hM _ .addZero
  have hs : ∀ x y : Num M, plus x (succ y) = succ (plus x y) := hM _ .addSucc
  constructor
  · rintro ⟨d,hd⟩
    have eq := hinj _ _ ((hs i d).symm.trans hd)
    rcases hp d with rfl | ⟨v,rfl⟩
    · exact Or.inr ((h0 i).symm.trans eq)
    · exact Or.inl ⟨v,eq⟩
  · rintro (⟨d,hd⟩ | rfl)
    · exact ⟨succ d,(hs _ _).trans (congrArg (succ (M := M)) hd)⟩
    · exact ⟨zero M,(hs _ _).trans (congrArg (succ (M := M)) (h0 _))⟩

private theorem openClosure {F : SortContext sig} (φ : OpenFormula sig F)
    (h : (Metatheory.Formula.forall_close φ).TrueIn M) (η : Env M [] F) : φ.satisfies η := by
  induction F with
  | nil =>
    have eq : η = Env.empty := by
      apply Env.ext <;> intro _ v <;> cases v
    exact eq ▸ h
  | cons s F ih =>
    let tail : Env M [] F := ⟨η.boundVal, fun v => η.freeVal (.there v)⟩
    have head := (Formula.satisfies_forallFreeTop tail φ).mp (ih (φ.forallFreeTop s) h tail) (η.freeVal .here)
    have eq : tail.pushFree (η.freeVal (.here : Variable (s :: F) s)) = η := by
      apply Env.ext
      · intro _ v; cases v
      · intro _ v; cases v <;> rfl
    exact eq ▸ head

/-- Specialising one closed comprehension instance in a model gives its set
for the selected parameters. This only assumes that particular instance. -/
theorem comprehension_read {F : SortContext sig} (φ : OpenFormula sig (N::F))
    (h : (Metatheory.Formula.forall_close
      (Item1Comprehension.comprehension language.toMembership φ)).TrueIn M)
    (η : Env M [] F) : ∃ P : Real M, ∀ n, member n P ↔ φ.satisfies (η.pushFree n) := by
  obtain ⟨P,hP⟩ := openClosure _ h η
  refine ⟨P,fun n => ?_⟩
  have hn := hP n
  simp only [Formula.satisfies] at hn
  rw [Formula.satisfies_substitute] at hn
  apply hn.trans
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N::F) => φ.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; cases v <;> rfl

/-- Induction on the numerical extension of an object formula with parameters. -/
theorem inductionOnFormula (hM : Theory.Models M Z2) {F : SortContext sig}
    (φ : OpenFormula sig (N::F)) (η : Env M [] F) (P : Num M → Prop)
    (read : ∀ i, φ.satisfies (η.pushFree i) ↔ P i)
    (base : P (zero M)) (step : ∀ i, P i → P (succ i)) : ∀ i, P i := by
  obtain ⟨X,hX⟩ := comprehension_read φ (hM _ (.comprehension φ)) η
  have spec (i) := (hX i).trans (read i)
  have ind : ∀ Q : Real M, (member (zero M) Q ∧ (∀ i, member i Q → member (succ i) Q)) →
      ∀ i, member i Q := hM _ .induction
  exact fun i => (spec i).mp (ind X ⟨(spec _).mpr base,
    fun j hj => (spec _).mpr (step j ((spec _).mp hj))⟩ i)

private abbrev memberAt (x : NT B F) (Z : DiagramFormula.ST B F) : Formula sig B F :=
  .rel () (.cons x (.cons Z .nil))

def appendFormula : OpenFormula sig [N,N,S,S] :=
  let x : NT [] [N,N,S,S] := .fvar .here
  let i : NT [] [N,N,S,S] := .fvar (.there .here)
  let old : DiagramFormula.ST [] [N,N,S,S] := .fvar (.there (.there .here))
  let row : DiagramFormula.ST [] [N,N,S,S] := .fvar (.there (.there (.there .here)))
  .disj (memberAt x old) (.existsE N (.conj (.equal (lift x) (pairAt (lift i) last))
    (memberAt last (lift row))))

private def emptyFormula : OpenFormula sig [N] := .falsum

def emptyAxiom : Sentence sig := Metatheory.Formula.forall_close
  (Item1Comprehension.comprehension language.toMembership emptyFormula)

def appendAxiom : Sentence sig := Metatheory.Formula.forall_close
  (Item1Comprehension.comprehension language.toMembership appendFormula)

def empty_hilbert : HilbertDerivation Z2 [] emptyAxiom.fromSentence :=
  .theory_axiom (.comprehension emptyFormula)

def append_hilbert : HilbertDerivation Z2 [] appendAxiom.fromSentence :=
  .theory_axiom (.comprehension appendFormula)

theorem append_arithmetic : DiagramFormula.numberQuantifiers appendFormula = true := rfl

theorem emptySet (h : emptyAxiom.TrueIn M) : ∃ P : Real M, ∀ x, ¬member x P := by
  obtain ⟨P,hP⟩ := comprehension_read emptyFormula h Env.empty
  exact ⟨P,fun x => (hP x).mp⟩

theorem appendSet (h : appendAxiom.TrueIn M) (old row : Real M) (i : Num M) :
    ∃ P : Real M, ∀ x, member x P ↔ member x old ∨ ∃ u, x = pair i u ∧ member u row := by
  let η := (((Env.empty (M := M)).pushFree (sort := S) row).pushFree (sort := S) old).pushFree (sort := N) i
  obtain ⟨P,hP⟩ := comprehension_read appendFormula h η
  refine ⟨P,fun x => (hP x).trans ?_⟩
  simp only [appendFormula, Formula.satisfies, memberAt, last, pairAt, addAt, mulAt, lift,
    Term.eval, Arguments.eval, Term.eval_weakenBound]
  rfl

/-- The numerical index of the empty column and one extension operation are
all that is needed from A to pack a tuple already supplied one column at a time. -/
theorem packPrefix (hM : Theory.Models M Z2) (A Z : Real M)
    (empty : ∃ k, ∀ x, ¬column A k x)
    (append : ∀ k c i, ∃ t, ∀ x, column A t x ↔
      column A k x ∨ ∃ u, x = pair i u ∧ column A c u)
    (n : Num M) (h : supplied A Z n) : ∃ k, isPrefix A k Z n := by
  apply inductionOnFormula hM packingFormula (params A Z)
    (fun j => supplied A Z j → ∃ k, isPrefix A k Z j) (packing_read A Z) ?_ ?_ n h
  · intro _
    obtain ⟨k,hk⟩ := empty
    exact ⟨k, fun x => ⟨fun hx => (hk x hx).elim, fun ⟨i,_,hi,_⟩ => (below_zero hM i hi).elim⟩⟩
  · intro j hj hs
    obtain ⟨k,hk⟩ := hj (fun i hi => hs i ((below_succ hM i j).mpr (Or.inl hi)))
    obtain ⟨c,hc⟩ := hs j ((below_succ hM j j).mpr (Or.inr rfl))
    obtain ⟨t,ht⟩ := append k c j
    refine ⟨t,fun x => (ht x).trans ⟨?_,?_⟩⟩
    · rintro (old | ⟨u,eq,row⟩)
      · obtain ⟨i,u,hi,eq,row⟩ := (hk x).mp old
        exact ⟨i,u,(below_succ hM _ _).mpr (.inl hi),eq,row⟩
      · exact ⟨j,u,(below_succ hM _ _).mpr (.inr rfl),eq,(hc u).mp row⟩
    · rintro ⟨i,u,hi,eq,row⟩
      rcases (below_succ hM _ _).mp hi with hi | rfl
      · exact Or.inl ((hk x).mpr ⟨i,u,hi,eq,row⟩)
      · exact Or.inr ⟨u,eq,(hc u).mpr row⟩

/-- The indices in a coded model are closed under adjoining one number. -/
def HasInsertion (A : Real M) : Prop :=
  ∀ k z : Num M, ∃ t, ∀ x, column A t x ↔ column A k x ∨ x = z

private def insertBody : OpenFormula sig [N,N,S] :=
  let x : NT [] [N,N,S] := .fvar .here
  let z : NT [] [N,N,S] := .fvar (.there .here)
  let P : DiagramFormula.ST [] [N,N,S] := .fvar (.there (.there .here))
  .disj (memberAt x P) (.equal x z)

def insertAxiom : Sentence sig := Metatheory.Formula.forall_close
  (Item1Comprehension.comprehension language.toMembership insertBody)

def insert_hilbert : HilbertDerivation Z2 [] insertAxiom.fromSentence :=
  .theory_axiom (.comprehension insertBody)

theorem insertSet (h : insertAxiom.TrueIn M) (P : Real M) (z : Num M) :
    ∃ Q : Real M, ∀ x, member x Q ↔ member x P ∨ x = z := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) P).pushFree (sort := N) z
  exact comprehension_read insertBody h η

private def maskFormula : OpenFormula sig [N,S,S] :=
  let n : NT [N,N] [N,S,S] := .fvar .here
  let A : DiagramFormula.ST [N,N] [N,S,S] := .fvar (.there .here)
  let Z : DiagramFormula.ST [N,N] [N,S,S] := .fvar (.there (.there .here))
  .existsE N (.forallE N (.iff (columnAt A prev last) (.conj (belowAt last n) (memberAt last Z))))

/-- Every unary mask on the internal interval [0,n) has a representative in A. -/
theorem finiteMask (hM : Theory.Models M Z2) (A Z : Real M)
    (empty : ∃ k, ∀ x, ¬column A k x) (insert : HasInsertion A) (n : Num M) :
    ∃ k, ∀ i, below i n → (column A k i ↔ member i Z) := by
  let P := fun t : Num M => ∃ k, ∀ i, column A k i ↔ below i t ∧ member i Z
  have all := inductionOnFormula hM maskFormula (params A Z) P (by
    intro j
    simp only [maskFormula,Formula.satisfies,column_read,below_read]
    rfl) (by
    obtain ⟨k,hk⟩ := empty
    exact ⟨k,fun i => ⟨fun hx => (hk i hx).elim,fun ⟨hi,_⟩ => (below_zero hM i hi).elim⟩⟩) (by
    rintro j ⟨k,hk⟩
    by_cases hit : member j Z
    · obtain ⟨t,ht⟩ := insert k j
      refine ⟨t,fun i => (ht i).trans ?_⟩
      rw [hk i, below_succ hM i j]
      constructor
      · rintro (⟨hi,h⟩ | rfl)
        · exact ⟨.inl hi,h⟩
        · exact ⟨.inr rfl,hit⟩
      · rintro ⟨hi,h⟩
        exact hi.elim (fun hj => .inl ⟨hj,h⟩) Or.inr
    · refine ⟨k,fun i => (hk i).trans ?_⟩
      rw [below_succ hM i j]
      constructor
      · exact fun ⟨hi,h⟩ => ⟨.inl hi,h⟩
      · rintro ⟨hi,h⟩
        rcases hi with hi | rfl
        · exact ⟨hi,h⟩
        · exact (hit h).elim)
  obtain ⟨k,hk⟩ := all n
  exact ⟨k,fun i hi => ⟨fun h => ((hk i).mp h).2,fun h => (hk i).mpr ⟨hi,h⟩⟩⟩

/-- A lower-model slot giving the truth values of any fixed formula on a finite interval. -/
theorem truthMask (hM : Theory.Models M Z2) (A : Real M) (empty : ∃ k, ∀ x, ¬column A k x)
    (insert : HasInsertion A) (φ : OpenFormula sig (N::F)) (η : Env M [] F) (n : Num M) :
    ∃ k, ∀ i, below i n → (column A k i ↔ φ.satisfies (η.pushFree i)) := by
  obtain ⟨Z,hZ⟩ := comprehension_read φ (hM _ (.comprehension φ)) η
  obtain ⟨k,hk⟩ := finiteMask hM A Z empty insert n
  exact ⟨k,fun i hi => (hk i hi).trans (hZ i)⟩

private def graphBindings (F : SortContext sig) : Substitution sig [] (N::N::F) [N,N] (N::F) :=
  .map (fun v => nomatch v) (fun v => match v with
    | .here => .bvar .here
    | .there .here => .bvar (.there .here)
    | .there (.there p) => .fvar (.there p))

/-- At input z, test whether z is a pair (i,j) satisfying φ with the
original parameters. In φ the newest free number is j and the next is i. -/
def graphBody {F : SortContext sig} (φ : OpenFormula sig (N::N::F)) : OpenFormula sig (N::F) :=
  .existsE N (.existsE N (.conj (.equal (.fvar .here) (pairAt prev last)) (φ.substitute (graphBindings F))))

theorem graphBody_read {F : SortContext sig} (φ : OpenFormula sig (N::N::F)) (η : Env M [] F) (z : Num M) :
    (graphBody φ).satisfies (η.pushFree z) ↔
      ∃ i j : Num M, z = pair i j ∧ φ.satisfies ((η.pushFree i).pushFree j) := by
  simp only [graphBody, Formula.satisfies, Formula.satisfies_substitute]
  apply exists_congr; intro i
  apply exists_congr; intro j
  apply and_congr Iff.rfl
  apply Iff.of_eq
  apply congrArg (fun e : Env M [] (N::N::F) => φ.satisfies e)
  apply Env.ext
  · intro _ v; cases v
  · intro s v
    cases s <;> cases v <;> first | rfl | (rename_i v; cases v <;> rfl)

/-- Comprehension assembles the entire binary truth graph in the ambient
model. Injectivity identifies a pair's witnesses with the queried inputs. -/
theorem truthGraph (hM : Theory.Models M Z2)
    (injective : ∀ i j r s : Num M, pair i j = pair r s → i = r ∧ j = s)
    (φ : OpenFormula sig (N::N::F)) (η : Env M [] F) :
    ∃ Z : Real M, ∀ i j, column Z i j ↔ φ.satisfies ((η.pushFree i).pushFree j) := by
  obtain ⟨Z,hZ⟩ := comprehension_read (graphBody φ) (hM _ (.comprehension (graphBody φ))) η
  refine ⟨Z,fun i j => ((hZ _).trans (graphBody_read φ η (pair i j))).trans ⟨?_,?_⟩⟩
  · rintro ⟨r,s,eq,h⟩
    obtain ⟨rfl,rfl⟩ := injective _ _ _ _ eq
    exact h
  · exact fun h => ⟨i,j,rfl,h⟩

/-- One slot in A gives the exact truth values of φ throughout the internal
square, for the original ambient parameters. The bound covers its paired indices. -/
theorem binaryTruthMask (hM : Theory.Models M Z2) (A : Real M)
    (empty : ∃ k, ∀ x, ¬column A k x) (insert : HasInsertion A)
    (injective : ∀ i j r s : Num M, pair i j = pair r s → i = r ∧ j = s)
    (φ : OpenFormula sig (N::N::F)) (η : Env M [] F) (n bound : Num M)
    (bounded : ∀ i j, below i n → below j n → below (pair i j) bound) :
    ∃ k, ∀ i, below i n → ∀ j, below j n →
      (column A k (pair i j) ↔ φ.satisfies ((η.pushFree i).pushFree j)) := by
  obtain ⟨Z,hZ⟩ := truthGraph hM injective φ η
  obtain ⟨k,hk⟩ := finiteMask hM A Z empty insert bound
  exact ⟨k,fun i hi j hj => (hk _ (bounded i j hi hj)).trans (hZ i j)⟩

end Z2BM4.DiagramColumns
