import Z2BM4.Converse.DiagramPairing

/-! Finite tables over the number domain of a model of Z₂. A word is a nested
list of numerical keys, using zero for the empty list. A set of pairs
(countdown, suffix) certifies a read. At each visited suffix the key either
matches its head or the countdown falls by one. The word and its decoder work
at every internal width. -/
namespace Z2BM4.FiniteDiagramCode
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column pair zero succ below pairAt columnAt belowAt)

universe u
variable {M : Structure.{0,0,0,u} sig}

def cons (head tail : Num M) : Num M := succ (pair head tail)

private def Valid (T : Real M) (key : Num M) : Prop :=
  ∀ level word, column T level word → ∃ head tail, word = cons head tail ∧
    (head = key ∨ ∃ prior, level = succ prior ∧ column T prior tail)

def Reads (word key : Num M) : Prop :=
  ∃ (T : Real M) (level : Num M), column T level word ∧ Valid T key

private theorem extend (h : Theory.Models M Z2) (T : Real M) (level word : Num M) :
    ∃ Q : Real M, ∀ i w, column Q i w ↔ column T i w ∨ (i = level ∧ w = word) := by
  obtain ⟨Q,spec⟩ := DiagramColumns.insertSet (h _ (.comprehension _)) T (pair level word)
  refine ⟨Q,fun i w => (spec _).trans (or_congr Iff.rfl ⟨DiagramPairing.injective h,?_⟩)⟩
  rintro ⟨rfl,rfl⟩
  rfl

private theorem addRoot (h : Theory.Models M Z2) {T : Real M} {level head tail key : Num M}
    (valid : Valid T key) (step : head = key ∨ ∃ j, level = succ j ∧ column T j tail) :
    Reads (cons head tail) key := by
  obtain ⟨Q,spec⟩ := extend h T level (cons head tail)
  refine ⟨Q,level,(spec _ _).mpr (.inr ⟨rfl,rfl⟩),?_⟩
  intro i w occurs
  rcases (spec i w).mp occurs with old | ⟨rfl,rfl⟩
  · obtain ⟨a,t,eq,matchOrPrior⟩ := valid i w old
    exact ⟨a,t,eq,matchOrPrior.imp_right (fun ⟨j,ij,jt⟩ => ⟨j,ij,(spec j t).mpr (.inl jt)⟩)⟩
  · exact ⟨head,tail,rfl,step.imp_right (fun ⟨j,ij,jt⟩ => ⟨j,ij,(spec j tail).mpr (.inl jt)⟩)⟩

theorem reads_zero (h : Theory.Models M Z2) (x : Num M) : ¬ Reads (zero M) x := by
  rintro ⟨T,i,root,valid⟩
  obtain ⟨a,t,eq,_⟩ := valid _ _ root
  have nonzero : ∀ z : Num M, succ z ≠ zero M := h _ .nonzero
  exact nonzero _ eq.symm

theorem reads_cons (h : Theory.Models M Z2) (a t x : Num M) :
    Reads (cons a t) x ↔ a = x ∨ Reads t x := by
  constructor
  · rintro ⟨T,i,root,valid⟩
    obtain ⟨a',t',eq,step⟩ := valid _ _ root
    have cancel : ∀ y z : Num M, succ y = succ z → y = z := h _ .injective
    obtain ⟨rfl,rfl⟩ := DiagramPairing.injective h (cancel _ _ eq)
    exact step.imp_right (fun ⟨j,_,jt⟩ => ⟨T,j,jt,valid⟩)
  · rintro (eq | ⟨T,i,root,valid⟩)
    · obtain ⟨T,empty⟩ := DiagramColumns.emptySet (h _ (.comprehension _))
      exact addRoot h (T := T) (level := zero M) (fun _ _ mem => (empty _ mem).elim) (.inl eq)
    · exact addRoot h (level := succ i) valid (.inr ⟨i,rfl,root⟩)

private abbrev wk {B F : SortContext sig} {s t} (x : Term sig B F s) := x.weakenBound t
private abbrev v {B F : SortContext sig} {s} (i : Variable B s) : Term sig B F s := .bvar i
private abbrev suc (x : NT B F) : NT B F := .app (σ := sig) Func.succ (.cons x .nil)

private def nextAt (T : DiagramFormula.ST B F) (level tail : NT B F) : Formula sig B F :=
  .existsE N <| .conj (.equal (wk level) (suc (v .here))) (columnAt (wk T) (v .here) (wk tail))

private def nodeAt (T : DiagramFormula.ST B F) (key level word : NT B F) : Formula sig B F :=
  .existsE N <| .existsE N <| .conj
    (.equal (wk (wk word)) (suc (pairAt (v (.there .here)) (v .here))))
    (.disj (.equal (v (.there .here)) (wk (wk key))) (nextAt (wk (wk T)) (wk (wk level)) (v .here)))

private def validAt (T : DiagramFormula.ST B F) (key : NT B F) : Formula sig B F :=
  .forallE N <| .forallE N <| .imp (columnAt (wk (wk T)) (v (.there .here)) (v .here))
    (nodeAt (wk (wk T)) (wk (wk key)) (v (.there .here)) (v .here))

/-- One fixed formula for reading a numerical word; its only set quantifier
supplies the countdown trace. -/
def readAt (word key : NT B F) : Formula sig B F :=
  .existsE S <| .existsE N <| .conj (columnAt (v (.there .here)) (v .here) (wk (wk word)))
    (validAt (v (.there .here)) (wk (wk key)))

private theorem node_read (η : Env M B F) (T : DiagramFormula.ST B F) (key level word : NT B F) :
    (nodeAt T key level word).satisfies η ↔
      ∃ a t, word.eval η = cons a t ∧ (a = key.eval η ∨
        ∃ j, level.eval η = succ j ∧ column (T.eval η) j t) := by
  simp only [nodeAt,nextAt,Formula.satisfies,DiagramColumns.column_read,wk,Term.eval_weakenBound]
  rfl

theorem readAt_iff (η : Env M B F) (word key : NT B F) :
    (readAt word key).satisfies η ↔ Reads (word.eval η) (key.eval η) := by
  simp only [readAt,validAt,Formula.satisfies,node_read,DiagramColumns.column_read,wk,Term.eval_weakenBound]
  rfl

private def subsetAt (T : DiagramFormula.ST B F) (n word : NT B F) : Formula sig B F :=
  .forallE N <| .iff (readAt (wk word) (v .here))
    (.conj (belowAt (v .here) (wk n)) (.rel () (.cons (v .here) (.cons (wk T) .nil))))

private def maskFormula : OpenFormula sig [N,S] :=
  .existsE N (subsetAt (.fvar (.there .here)) (.fvar .here) (v .here))

/-- A real restricted to an arbitrary internal finite interval has a numerical
word that reads exactly its positive entries. All larger indices read false. -/
theorem codeMask (h : Theory.Models M Z2) (T : Real M) (n : Num M) :
    ∃ w : Num M, ∀ i, Reads w i ↔ below i n ∧ member i T := by
  let η := (Env.empty (M := M)).pushFree (sort := S) T
  apply DiagramColumns.inductionOnFormula h maskFormula η
    (fun m => ∃ w : Num M, ∀ i, Reads w i ↔ below i m ∧ member i T) ?_ ?_ ?_ n
  · intro m
    simp only [maskFormula,subsetAt,Formula.satisfies,readAt_iff,DiagramColumns.below_read,
      wk,Term.eval_weakenBound]
    rfl
  · exact ⟨zero M,fun i => ⟨fun yes => (reads_zero h i yes).elim,
      fun z => (DiagramColumns.below_zero h i z.1).elim⟩⟩
  · rintro m ⟨w,old⟩
    by_cases hit : member m T
    · refine ⟨cons m w,fun i => ?_⟩
      rw [reads_cons h,old,DiagramColumns.below_succ h]
      constructor
      · rintro (rfl | ⟨small,yes⟩)
        · exact ⟨.inr rfl,hit⟩
        · exact ⟨.inl small,yes⟩
      · rintro ⟨small | rfl,yes⟩
        · exact .inr ⟨small,yes⟩
        · exact .inl rfl
    · refine ⟨w,fun i => ?_⟩
      rw [old,DiagramColumns.below_succ h]
      exact ⟨fun ⟨small,yes⟩ => ⟨.inl small,yes⟩,
        fun ⟨small,yes⟩ => ⟨small.resolve_right (fun eq => hit (eq ▸ yes)),yes⟩⟩

/-- The internal comprehension instance for the decoded set of positive keys. -/
def decodedSet : OpenFormula sig [N,N] :=
  readAt (.fvar (.there .here)) (.fvar .here)

def decodedComprehension : Sentence sig :=
  Metatheory.Formula.forall_close (Item1Comprehension.comprehension language.toMembership decodedSet)

def derivesDecodedComprehension : HilbertDerivation Z2 [] decodedComprehension.fromSentence :=
  .theory_axiom (.comprehension decodedSet)

theorem decodedReal (h : Theory.Models M Z2) (w : Num M) :
    ∃ T : Real M, ∀ i, member i T ↔ Reads w i := by
  let η := (Env.empty (M := M)).pushFree (sort := N) w
  obtain ⟨T,spec⟩ := DiagramColumns.comprehension_read decodedSet (h _ (.comprehension _)) η
  exact ⟨T,fun i => (spec i).trans (readAt_iff (η.pushFree i) _ _)⟩

/-- A numerical code for all pair facts of an object formula on an internal square. -/
theorem codeSquare (h : Theory.Models M Z2) (φ : OpenFormula sig (N::N::F)) (η : Env M [] F) (n : Num M) :
    ∃ w : Num M, ∀ i j, below i n → below j n →
      (Reads w (pair i j) ↔ φ.satisfies ((η.pushFree i).pushFree j)) := by
  obtain ⟨T,repr⟩ := DiagramColumns.truthGraph h (fun _ _ _ _ => DiagramPairing.injective h) φ η
  obtain ⟨w,word⟩ := codeMask h T (pair n n)
  exact ⟨w,fun i j hi hj => (word (pair i j)).trans
    ((and_iff_right (DiagramPairing.belowDiagonal h hi hj)).trans (repr i j))⟩

private def functionalAt (T : DiagramFormula.ST B F) (n : NT B F) : Formula sig B F :=
  .forallE N <| .imp (belowAt (v .here) (wk n)) <| .existsE N <| .conj
    (columnAt (wk (wk T)) (v (.there .here)) (v .here))
    (.forallE N <| .imp (columnAt (wk (wk (wk T))) (v (.there (.there .here))) (v .here))
      (.equal (v .here) (v (.there .here))))

private def exactAt (T : DiagramFormula.ST B F) (n w : NT B F) : Formula sig B F :=
  .forallE N <| .forallE N <| .iff (readAt (wk (wk w)) (pairAt (v (.there .here)) (v .here)))
    (.conj (belowAt (v (.there .here)) (wk (wk n))) (columnAt (wk (wk T)) (v (.there .here)) (v .here)))

private def graphFormula : OpenFormula sig [N,S] :=
  .imp (functionalAt (.fvar (.there .here)) (.fvar .here))
    (.existsE N <| exactAt (.fvar (.there .here)) (.fvar .here) (v .here))

def Functional (T : Real M) (n : Num M) : Prop :=
  ∀ i, below i n → ∃ v, column T i v ∧ ∀ u, column T i u → u = v

/-- At a functional section the word retains the numerical value itself.
There is no bound on the values and no choice of a sequence of reals. -/
theorem codeGraph (h : Theory.Models M Z2) (T : Real M) (n : Num M) (fn : Functional T n) :
    ∃ w : Num M, ∀ i x, Reads w (pair i x) ↔ below i n ∧ column T i x := by
  let η := (Env.empty (M := M)).pushFree (sort := S) T
  apply DiagramColumns.inductionOnFormula h graphFormula η
    (fun m => Functional T m → ∃ w : Num M, ∀ i x, Reads w (pair i x) ↔ below i m ∧ column T i x)
    ?_ ?_ ?_ n fn
  · intro m
    simp only [graphFormula,functionalAt,exactAt,Formula.satisfies,readAt_iff,
      DiagramColumns.below_read,DiagramColumns.column_read,wk,Term.eval_weakenBound]
    rfl
  · exact fun _ => ⟨zero M,fun i x => ⟨fun yes => (reads_zero h _ yes).elim,
      fun z => (DiagramColumns.below_zero h i z.1).elim⟩⟩
  · intro m ih supplied
    obtain ⟨w,old⟩ := ih (fun i hi => supplied i ((DiagramColumns.below_succ h i m).mpr (.inl hi)))
    obtain ⟨v,entry,unique⟩ := supplied m ((DiagramColumns.below_succ h m m).mpr (.inr rfl))
    refine ⟨cons (pair m v) w,fun i x => ?_⟩
    rw [reads_cons h,old,DiagramColumns.below_succ h]
    constructor
    · rintro (eq | ⟨small,present⟩)
      · obtain ⟨rfl,rfl⟩ := DiagramPairing.injective h eq
        exact ⟨.inr rfl,entry⟩
      · exact ⟨.inl small,present⟩
    · rintro ⟨small | rfl,present⟩
      · exact .inr ⟨small,present⟩
      · exact .inl (congrArg (pair i) (unique x present).symm)

end Z2BM4.FiniteDiagramCode
