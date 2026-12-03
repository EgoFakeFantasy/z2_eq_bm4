import Z2BM4.Converse.DiagramRecursion

/-! Copying of numerical tuples in the ordinary row recursion. Transport
of a tuple requests a code for one finite functional graph. Its entries
are exactly the images under the actual isomorphism graph. -/
namespace Z2BM4.OrdinaryReflection

open YesMetaZFC.Logic YesMetaZFC.Logic.FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT indexBelow historyEntry)
open GraphRow (Tuple TupleBelow EntryValue CodedReflects Copies)
open DiagramColumns (Real Num member column columnAt)
open OrdinalChart (Code IsoGraph)
universe u
variable {M : Structure.{0,0,0,u} sig}

/-- Reading of an ordinary row in its actual guarded chart and history. -/
theorem row_iff {W : Code M} (wo : OrdinalChart.IsWellOrder W)
    {h : Num M} {o H : Real M} (ord : ∀ x y, DiagramFormula.labelLess o x y ↔ W.lt x y)
    (rows : DiagramRecursion.RowsOn W h o H) (b : Num M) (bf : member b W.field) (k a : Num M) :
    historyEntry H k a b ↔ W.lt a b ∧ indexBelow k h ∧ CodedReflects W.lt (historyEntry H) h k a b := by
  have trans : ∀ {x y z}, DiagramFormula.labelLess o x y → DiagramFormula.labelLess o y z → DiagramFormula.labelLess o x z :=
    fun {_ _ _} xy yz => (ord _ _).mpr (wo.trans ((ord _ _).mp xy) ((ord _ _).mp yz))
  have rel : DiagramFormula.labelLess o = W.lt := funext fun x => funext fun y => propext (ord x y)
  exact (rows b bf k a).trans (rel ▸ GraphRow.rowStep_copy a b k h o H trans)

/-- The arithmetic sequence-coding interface, with the same decoding
relation used by rowStep. It quantifies over actual reals in this model. -/
def FiniteCoding (M : Structure.{0,0,0,u} sig) : Prop :=
  ∀ (P : Real M) (n : Num M), (∀ i, indexBelow i n →
    ∃ y, column P i y ∧ ∀ z, column P i z → z = y) →
      ∃ q, ∀ i, indexBelow i n → ∀ y, EntryValue q i y ↔ column P i y

theorem finiteCoding (hM : Theory.Models M Z2) : FiniteCoding M := GraphRow.code hM

/-- Both codes have the same length. At each valid index their actual
entries are related by R. -/
def Aligned (R : Num M → Num M → Prop) (n f g : Num M) : Prop :=
  ∀ i, indexBelow i n → ∀ x, EntryValue f i x → ∀ y, EntryValue g i y → R x y

private def oriented (G : Real M) (back : Bool) (x y : Num M) : Prop :=
  if back then column G y x else column G x y

private def imageFormula (back : Bool) : OpenFormula sig [N,N,N,S] :=
  let y : NT [N] [N,N,N,S] := .fvar .here
  let i : NT [N] [N,N,N,S] := .fvar (.there .here)
  let f : NT [N] [N,N,N,S] := .fvar (.there (.there .here))
  let G : DiagramFormula.ST [N] [N,N,N,S] := .fvar (.there (.there (.there .here)))
  let x : NT [N] [N,N,N,S] := .bvar .here
  .existsE N (.conj (GraphRow.entry f i x) (if back then columnAt G y x else columnAt G x y))

/-- The image graph exists without sequence coding. Comprehension uses
the original tuple code and the isomorphism graph as parameters. -/
theorem imageGraph (hM : Theory.Models M Z2) (G : Real M) (back : Bool) (f : Num M) :
    ∃ P : Real M, ∀ i y, column P i y ↔ ∃ x, EntryValue f i x ∧ oriented G back x y := by
  let η := ((Env.empty (M := M)).pushFree (sort := S) G).pushFree (sort := N) f
  obtain ⟨P,p⟩ := DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) (imageFormula back) η
  refine ⟨P,fun i y => (p i y).trans ?_⟩
  cases back <;> simp only [imageFormula,Formula.satisfies,GraphRow.entry_read] <;> rfl

private theorem mapTuple (hM : Theory.Models M Z2)
    (G : Real M) (back : Bool) {left right : Num M → Num M → Prop} {b c n f : Num M}
    (src : TupleBelow left n f b)
    (total : ∀ x, left x b → ∃ y, oriented G back x y)
    (bounded : ∀ x y, oriented G back x y → right y c)
    (unique : ∀ x y z, oriented G back x y → oriented G back x z → y = z) :
    ∃ g, TupleBelow right n g c ∧ Aligned (oriented G back) n f g := by
  obtain ⟨P,p⟩ := imageGraph hM G back f
  have functional (i) (hi : indexBelow i n) : ∃ y, column P i y ∧ ∀ z, column P i z → z = y := by
    obtain ⟨x,fx,uniq⟩ := src.1 i hi
    obtain ⟨y,xy⟩ := total x (src.2 i hi x fx)
    refine ⟨y,(p i y).mpr ⟨x,fx,xy⟩,?_⟩
    intro z hz
    obtain ⟨u,fu,uz⟩ := (p i z).mp hz
    obtain rfl := uniq u fu
    exact unique _ _ _ uz xy
  obtain ⟨g,coded⟩ := finiteCoding hM P n functional
  have atIndex i (hi : indexBelow i n) y := (coded i hi y).trans (p i y)
  refine ⟨g,⟨?_,?_⟩,?_⟩
  · intro i hi
    obtain ⟨y,yes,uniq⟩ := functional i hi
    exact ⟨y,(coded i hi y).mpr yes,fun z hz => uniq z ((coded i hi z).mp hz)⟩
  · intro i hi y gy
    obtain ⟨x,_,xy⟩ := (atIndex i hi y).mp gy
    exact bounded x y xy
  · intro i hi x fx y gy
    obtain ⟨u,fu,uy⟩ := (atIndex i hi y).mp gy
    obtain ⟨v,_,uniq⟩ := src.1 i hi
    exact ((uniq u fu).trans (uniq x fx).symm) ▸ uy

/-- Push and pull work at the same internally given length, including for
a nonstandard width. Both use the same real isomorphism G. -/
theorem tupleTransport (hM : Theory.Models M Z2)
    {A B : Code M} {b c : Num M} {G : Real M} (iso : IsoGraph A b B c G) :
    (∀ n f, TupleBelow A.lt n f b → ∃ g, TupleBelow B.lt n g c ∧ Aligned (column G) n f g) ∧
    (∀ n g, TupleBelow B.lt n g c → ∃ f, TupleBelow A.lt n f b ∧ Aligned (fun y x => column G x y) n g f) := by
  obtain ⟨bounds,dom,onto,pres⟩ := iso
  refine ⟨fun n f src => mapTuple hM G false src dom (fun x y h => (bounds x y h).2)
    (fun x _ _ a b => ((pres _ _ _ _ a b).1).mp (rfl : x = x)),?_⟩
  intro n g src
  exact mapTuple hM G true src onto (fun y x h => (bounds x y h).1)
    (fun y _ _ a b => ((pres _ _ _ _ a b).1).mpr (rfl : y = y))

private theorem copyAcross {A B : Code M} {G : Num M → Num M → Prop}
    {a b a' b' h k : Num M} {E E' : Num M → Num M → Num M → Prop}
    (tr : ∀ {x y z}, A.lt x y → A.lt y z → A.lt x z) (ab : A.lt a b) (aa : G a a')
    (map : ∀ n f, TupleBelow A.lt n f b → ∃ g, TupleBelow B.lt n g b' ∧ Aligned G n f g)
    (pull : ∀ n g, TupleBelow B.lt n g b' → ∃ f, TupleBelow A.lt n f b ∧ Aligned (fun y x => G x y) n g f)
    (pres : ∀ {x x' z z'}, G x x' → G z z' → (x = z ↔ x' = z') ∧ (A.lt x z ↔ B.lt x' z'))
    (inside : ∀ l, ∀ {x x' z z'}, G x x' → G z z' → (E l x z ↔ E' l x' z'))
    (boundary : ∀ l, indexBelow l k → ∀ {x x'}, G x x' → (E l x b ↔ E' l x' b'))
    (copies : CodedReflects A.lt E h k a b) : CodedReflects B.lt E' h k a' b' := by
  intro n f' src'
  obtain ⟨f,src,pulled⟩ := pull n f' src'
  obtain ⟨g,tg,cp⟩ := copies n f src
  have gb : TupleBelow A.lt n g b := by
    refine ⟨tg,?_⟩
    intro i hi y gy
    obtain ⟨x,fx,_⟩ := src.1 i hi
    exact tr (cp i hi x fx y gy).1 ab
  obtain ⟨g',dst,mapped⟩ := map n g gb
  refine ⟨g',dst.1,?_⟩
  intro i hi x' fx' y' gy'
  obtain ⟨x,fx,_⟩ := src.1 i hi
  obtain ⟨y,gy,_⟩ := tg i hi
  have xx := pulled i hi x' fx' x fx
  have yy := mapped i hi y gy y' gy'
  obtain ⟨ya,fix,keep,rest⟩ := cp i hi x fx y gy
  refine ⟨(pres yy aa).2.mp ya,fun q => (pres yy xx).1.mp (fix ((pres xx aa).2.mpr q)),?_,?_⟩
  · intro l lk edge
    exact (inside l yy aa).mp (keep l lk ((boundary l lk xx).mpr edge))
  · intro j hj z' fz' w' gw'
    obtain ⟨z,fz,_⟩ := src.1 j hj
    obtain ⟨w,gw,_⟩ := tg j hj
    have zz := pulled j hj z' fz' z fz
    have ww := mapped j hj w gw w' gw'
    obtain ⟨order,edges⟩ := rest j hj z fz w gw
    exact ⟨fun q => (pres yy ww).2.mp (order ((pres xx zz).2.mpr q)),
      fun l lh edge => (inside l yy ww).mp (edges l lh ((inside l xx zz).mpr edge))⟩

/-- One row equation transports across the actual isomorphism of segments.
The two induction hypotheses refer to all rows at interior right endpoints
and to strictly smaller rows at the current right endpoint, respectively. -/
theorem stepTransport (hM : Theory.Models M Z2)
    {A B : Code M} (wa : OrdinalChart.IsWellOrder A) (wb : OrdinalChart.IsWellOrder B)
    {o o' H K : Real M} {h k a b a' b' : Num M}
    (ordA : ∀ x y, DiagramFormula.labelLess o x y ↔ A.lt x y)
    (ordB : ∀ x y, DiagramFormula.labelLess o' x y ↔ B.lt x y)
    (rowsA : DiagramRecursion.RowsOn A h o H) (rowsB : DiagramRecursion.RowsOn B h o' K)
    {G : Real M} (iso : IsoGraph A b B b' G) (aa : column G a a')
    (inside : ∀ l, ∀ {x x' z z'}, column G x x' → column G z z' →
      (historyEntry H l x z ↔ historyEntry K l x' z'))
    (boundary : ∀ l, indexBelow l k → ∀ {x x'}, column G x x' →
      (historyEntry H l x b ↔ historyEntry K l x' b')) :
    historyEntry H k a b ↔ historyEntry K k a' b' := by
  obtain ⟨ab,ab'⟩ := iso.1 _ _ aa
  have pres := iso.2.2.2
  obtain ⟨push,pull⟩ := tupleTransport hM iso
  rw [row_iff wa ordA rowsA b ab.2.1 k a,row_iff wb ordB rowsB b' ab'.2.1 k a']
  constructor
  · rintro ⟨_,kh,cp⟩
    exact ⟨ab',kh,copyAcross wa.trans ab aa push pull (fun x z => pres _ _ _ _ x z) inside boundary cp⟩
  · rintro ⟨_,kh,cp⟩
    exact ⟨ab,kh,copyAcross wb.trans ab' aa pull push
      (fun x z => ⟨(pres _ _ _ _ x z).1.symm,(pres _ _ _ _ x z).2.symm⟩)
      (fun l {_ _ _ _} x z => (inside l x z).symm) (fun l lk {_ _} x => (boundary l lk x).symm) cp⟩

private def matchedEnd (b b' : Num M) (G : Real M) (z z' : Num M) : Prop :=
  (z = b ∧ z' = b') ∨ column G z z'

private def Bad (b b' : Num M) (G H K : Real M) (z l : Num M) : Prop :=
  ∃ x x' z', column G x x' ∧ matchedEnd b b' G z z' ∧
    ¬(historyEntry H l x z ↔ historyEntry K l x' z')

private def failed : OpenFormula sig [N,N,N,N,S,S,S] :=
  let k : NT [N,N,N] [N,N,N,N,S,S,S] := .fvar .here
  let z : NT [N,N,N] [N,N,N,N,S,S,S] := .fvar (.there .here)
  let b : NT [N,N,N] [N,N,N,N,S,S,S] := .fvar (.there (.there .here))
  let b' : NT [N,N,N] [N,N,N,N,S,S,S] := .fvar (.there (.there (.there .here)))
  let G : DiagramFormula.ST [N,N,N] [N,N,N,N,S,S,S] := .fvar (.there (.there (.there (.there .here))))
  let H : DiagramFormula.ST [N,N,N] [N,N,N,N,S,S,S] := .fvar (.there (.there (.there (.there (.there .here)))))
  let K : DiagramFormula.ST [N,N,N] [N,N,N,N,S,S,S] := .fvar (.there (.there (.there (.there (.there (.there .here))))))
  let x : NT [N,N,N] [N,N,N,N,S,S,S] := .bvar (.there (.there .here))
  let x' : NT [N,N,N] [N,N,N,N,S,S,S] := .bvar (.there .here)
  let z' : NT [N,N,N] [N,N,N,N,S,S,S] := .bvar .here
  .existsE N <| .existsE N <| .existsE N <| .conj (columnAt G x x') <| .conj
    (.disj (.conj (.equal z b) (.equal z' b')) (columnAt G z z'))
    (.neg (.iff (columnAt H k (DiagramColumns.pairAt x z)) (columnAt K k (DiagramColumns.pairAt x' z'))))

private theorem failures (hM : Theory.Models M Z2) (b b' : Num M) (G H K : Real M) :
    ∃ D : Real M, ∀ z l, column D z l ↔ Bad b b' G H K z l := by
  let η := (((((Env.empty (M := M)).pushFree (sort := S) K).pushFree (sort := S) H).pushFree
    (sort := S) G).pushFree (sort := N) b').pushFree (sort := N) b
  exact DiagramColumns.truthGraph hM (fun _ _ _ _ => DiagramPairing.injective hM) failed η

private theorem leastFailure (hM : Theory.Models M Z2) {A : Code M} (wa : OrdinalChart.IsWellOrder A)
    (D : Real M) (nonempty : ∃ z k, member z A.field ∧ column D z k) :
    ∃ z k, member z A.field ∧ column D z k ∧
      (∀ q, A.lt q z → ∀ l, ¬column D q l) ∧ (∀ l, indexBelow l k → ¬column D z l) := by
  let proj : OpenFormula sig [N,S] := .existsE N <| columnAt (.fvar (.there .here)) (.fvar .here) (.bvar .here)
  let η := (Env.empty (M := M)).pushFree (sort := S) D
  obtain ⟨P,p⟩ := DiagramColumns.comprehension_read proj (hM _ (.comprehension proj)) η
  change ∀ z, member z P ↔ ∃ l, column D z l at p
  obtain ⟨v,m,vf,hit⟩ := nonempty
  obtain ⟨z,zf,hz,least⟩ := wa.minimum P ⟨v,vf,(p v).mpr ⟨m,hit⟩⟩
  let slice : OpenFormula sig [N,N,S] := columnAt (.fvar (.there (.there .here))) (.fvar (.there .here)) (.fvar .here)
  obtain ⟨S',s⟩ := DiagramColumns.comprehension_read slice (hM _ (.comprehension slice)) (η.pushFree (sort := N) z)
  change ∀ l, member l S' ↔ column D z l at s
  obtain ⟨l,yes⟩ := (p z).mp hz
  obtain ⟨k,sk,minK⟩ := DiagramRecursion.numberMinimum hM S' ⟨l,(s l).mpr yes⟩
  exact ⟨z,k,zf,(s k).mp sk,fun q qz l h => least q qz ((p q).mpr ⟨l,h⟩),
    fun l lk h => minK l lk ((s l).mpr h)⟩

/-- The coded isomorphism transports every row on both its interior and its
upper endpoint. Minimization takes place first in the endpoint chart and
then in the model's numbers. No external induction on a nonstandard order
or sequence of chosen isomorphisms enters this argument. -/
theorem chartInvariant (hM : Theory.Models M Z2)
    {A B : Code M} (wa : OrdinalChart.IsWellOrder A) (wb : OrdinalChart.IsWellOrder B)
    {o o' H K : Real M} {h b b' : Num M}
    (ordA : ∀ x y, DiagramFormula.labelLess o x y ↔ A.lt x y)
    (ordB : ∀ x y, DiagramFormula.labelLess o' x y ↔ B.lt x y)
    (rowsA : DiagramRecursion.RowsOn A h o H) (rowsB : DiagramRecursion.RowsOn B h o' K)
    {G : Real M} (iso : IsoGraph A b B b' G) (l : Num M) {u u' v v' : Num M} (uu : column G u u')
    (vv : (v = b ∧ v' = b') ∨ column G v v') :
    historyEntry H l u v ↔ historyEntry K l u' v' := by
  apply Classical.byContradiction
  intro disagree
  obtain ⟨D,decl⟩ := failures hM b b' G H K
  have vf : member v A.field := vv.elim (fun e => e.1 ▸ (iso.1 _ _ uu).1.2.1)
    (fun rel => (iso.1 _ _ rel).1.1)
  obtain ⟨z,k,zf,hit,prev,lower⟩ := leastFailure hM wa D
    ⟨v,l,vf,(decl v l).mpr ⟨u,u',v',uu,vv,disagree⟩⟩
  obtain ⟨x,x',z',xx,zz,no⟩ := (decl z k).mp hit
  have zf' : member z' B.field := zz.elim (fun e => e.2 ▸ (iso.1 _ _ xx).2.2.1)
    (fun rel => (iso.1 _ _ rel).2.1)
  have xz : A.lt x z ↔ B.lt x' z' := zz.elim (fun ⟨ez,ez'⟩ =>
    ⟨fun _ => ez' ▸ (iso.1 _ _ xx).2,fun _ => ez ▸ (iso.1 _ _ xx).1⟩)
    (fun rel => (iso.2.2.2 _ _ _ _ xx rel).2)
  by_cases before : A.lt x z
  · have restricted : ∃ J, IsoGraph A z B z' J ∧
        ∀ t t', column J t t' ↔ column G t t' ∧ A.lt t z := by
      rcases zz with ⟨rfl,rfl⟩ | pair
      · exact ⟨G,iso,fun t t' => ⟨fun r => ⟨r,(iso.1 _ _ r).1⟩,And.left⟩⟩
      · exact iso.restrict hM wa.trans wb.trans pair
    obtain ⟨J,j,read⟩ := restricted
    apply no
    apply stepTransport hM wa wb ordA ordB rowsA rowsB j ((read x x').mpr ⟨xx,before⟩)
    · intro l t t' q q' tt qq
      obtain ⟨oldT,_⟩ := (read _ _).mp tt
      obtain ⟨oldQ,qz⟩ := (read _ _).mp qq
      exact Classical.byContradiction fun bad =>
        prev _ qz l ((decl q l).mpr ⟨t,t',q',oldT,.inr oldQ,bad⟩)
    · intro l lk t t' tt
      exact Classical.byContradiction fun bad =>
        lower _ lk ((decl z l).mpr ⟨t,t',z',(read _ _).mp tt |>.1,zz,bad⟩)
  · apply no
    exact ⟨fun e => (before ((row_iff wa ordA rowsA z zf k x).mp e).1).elim,
      fun e => (before (xz.mpr ((row_iff wb ordB rowsB z' zf' k x').mp e).1)).elim⟩

private theorem pointTransfer (hM : Theory.Models M Z2) {A B : Code M}
    (wa : OrdinalChart.IsWellOrder A) (wb : OrdinalChart.IsWellOrder B) {h k x b x' b' : Num M}
    {o o' H K : Real M} (ordA : ∀ u v, DiagramFormula.labelLess o u v ↔ A.lt u v)
    (ordB : ∀ u v, DiagramFormula.labelLess o' u v ↔ B.lt u v)
    (rowsA : DiagramRecursion.RowsOn A h o H) (rowsB : DiagramRecursion.RowsOn B h o' K)
    (bf : member b A.field) (xf' : member x' B.field)
    (xx : OrdinalChart.InitialIso A x B x') (bb : OrdinalChart.InitialIso A b B b')
    (yes : historyEntry H k x b) : historyEntry K k x' b' := by
  obtain ⟨G,iso⟩ := bb
  have xb := ((row_iff wa ordA rowsA b bf k x).mp yes).1
  obtain ⟨v,found⟩ := iso.2.1 x xb
  obtain ⟨J,j,_⟩ := iso.restrict hM wa.trans wb.trans found
  have equal : v = x' := OrdinalChart.point_unique hM wb (iso.1 _ _ found).2.1 xf' ⟨J,j⟩ xx
  subst v
  exact (chartInvariant hM wa wb ordA ordB rowsA rowsB iso k found (.inl ⟨rfl,rfl⟩)).mp yes

/-- Only the types of the two coordinates matter. The two supplied
initial isomorphisms may be represented by different graphs. -/
theorem pointInvariant (hM : Theory.Models M Z2) {A B : Code M}
    (wa : OrdinalChart.IsWellOrder A) (wb : OrdinalChart.IsWellOrder B) {h k x b x' b' : Num M}
    {o o' H K : Real M} (ordA : ∀ u v, DiagramFormula.labelLess o u v ↔ A.lt u v)
    (ordB : ∀ u v, DiagramFormula.labelLess o' u v ↔ B.lt u v)
    (rowsA : DiagramRecursion.RowsOn A h o H) (rowsB : DiagramRecursion.RowsOn B h o' K)
    (xf : member x A.field) (bf : member b A.field) (xf' : member x' B.field) (bf' : member b' B.field)
    (xx : OrdinalChart.InitialIso A x B x') (bb : OrdinalChart.InitialIso A b B b') :
    historyEntry H k x b ↔ historyEntry K k x' b' :=
  ⟨pointTransfer hM wa wb ordA ordB rowsA rowsB bf xf' xx bb,
    pointTransfer hM wb wa ordB ordA rowsB rowsA bf' xf (xx.symm hM) (bb.symm hM)⟩

end Z2BM4.OrdinaryReflection
