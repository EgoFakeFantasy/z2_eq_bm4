import Z2BM4.Converse.StandardCertificateBuild
import Z2BM4.Converse.StandardCertificateDiagram
import Z2BM4.Converse.CertificateSyntax

/-! A standard BM4 expansion supplies an arithmetic certificate in the
same format that the Henkin-model verifier reads. -/
namespace Z2BM4.StandardCertificateTrace
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge YesMetaZFC.BMS ExpansionCertificate
abbrev NumericRequest := CertificateSyntax.Req (M := fullModel)
abbrev Rule (H : Nat) (a : ValidArray) := CertificateSyntax.Rule (M := fullModel) H a.raw.length (ancestryMask H a)
private abbrev fact := @CertificateSyntax.fact fullModel

private theorem genericMono {M : Structure sig} {H w e e' : DiagramColumns.Num M}
    {P Q : DiagramColumns.Num M → Prop} (inc : ∀ u, P u → Q u)
    (edges : ∀ k i j, DiagramColumns.below k H → DiagramColumns.below i w → DiagramColumns.below j w →
      CertificateSyntax.Mark e k i j → CertificateSyntax.Mark e' k i j) {v : DiagramColumns.Num M}
    (rule : CertificateSyntax.Rule H w e P v) : CertificateSyntax.Rule H w e' Q v := by
  cases rule with
  | order i j ij jw => exact .order i j ij jw
  | bounded i hi => exact .bounded i hi
  | ancestor k i j kh iw jw e => exact .ancestor k i j kh iw jw (edges k i j kh iw jw e)
  | trans s x y z a b => exact .trans s x y z (inc _ a) (inc _ b)
  | forget k x y a => exact .forget k x y (inc _ a)
  | prepare r ok => exact .prepare r ⟨inc _ ok.pivot,ok.lowerTotal,ok.upperTotal,
      fun i x e => inc _ (ok.lower i x e),fun i x e => ⟨(ok.upper i x e).1.imp_left (inc _),inc _ (ok.upper i x e).2⟩,ok.smaller⟩
  | prefixOrder r i j x ok lo jw => exact .prefixOrder r i j x (inc _ ok) lo jw
  | imageBound r j ok jw => exact .imageBound r j (inc _ ok) jw
  | prefixRow r i j x y k ok lo hi e => exact .prefixRow r i j x y k (inc _ ok) lo hi (inc _ e)
  | inside r i j x y s ok lo hi e => exact .inside r i j x y s (inc _ ok) lo hi (inc _ e)
  | boundary r j x k ok hi kh e => exact .boundary r j x k (inc _ ok) hi kh (inc _ e)

theorem ruleMono (H : Nat) (a : ValidArray) : MonotoneRule (Rule H a) := by
  intro P Q inc v r
  exact genericMono (M := fullModel) inc (fun _ _ _ _ _ _ x => x) r

noncomputable def encodeLabel : Label → Nat :=
  Label.rec (motive := fun _ => Nat) (CertificateSyntax.col (M := fullModel)) 0
    (fun k _ _ n m _ _ j a b l u => CertificateSyntax.image (M := fullModel) ⟨k,a,b,n,m,vector l,vector u⟩ j)

noncomputable def encodeRequest (q : Request) : NumericRequest :=
  ⟨q.level,encodeLabel q.a,encodeLabel q.b,q.n,q.m,vector (fun i => encodeLabel (q.lower i)),
    vector (fun j => encodeLabel (q.upper j))⟩

def encodeKind : Kind → Nat
  | .lt => 0
  | .row k => k+1

private noncomputable abbrev item (s : Kind) (x y : Label) := fact (encodeKind s) (encodeLabel x) (encodeLabel y)

private theorem vectorTotal {n : Nat} (xs : Fin n → Nat) : CertificateSyntax.Tuple (M := fullModel) n (vector xs) := by
  intro i hi
  let t : Fin n := ⟨i,(below_iff i n).mp hi⟩
  exact ⟨xs t,(vectorEntry xs t _).mpr rfl,fun y hy => ((vectorEntry xs t y).mp hy).symm⟩

private theorem getLower (q : Request) (i : Fin q.n) :
    CertificateSyntax.Lower (encodeRequest q) i.val (encodeLabel (q.lower i)) :=
  ⟨(below_iff ..).mpr i.isLt,(vectorEntry _ i _).mpr rfl⟩

private theorem getUpper (q : Request) (j : Fin q.m) :
    CertificateSyntax.Upper (encodeRequest q) j.val (encodeLabel (q.upper j)) :=
  ⟨(below_iff ..).mpr j.isLt,(vectorEntry _ j _).mpr rfl⟩

private theorem requestSmaller (q : NumericRequest) : CertificateSyntax.Smaller q := by
  let l := pair q.lowerWidth q.lowerWord
  let u := pair q.upperWidth q.upperWord
  have bu := left_le_pair q.upperBound (pair l u)
  have ba := left_le_pair q.lowerBound (pair q.upperBound (pair l u))
  have inner := right_le_pair q.upperBound (pair l u)
  have lb := left_le_pair l u
  have ub := right_le_pair l u
  have ab := right_le_pair q.lowerBound (pair q.upperBound (pair l u))
  have kr : pair q.lowerBound (pair q.upperBound (pair l u)) ≤ q.key := right_le_pair _ _
  have pl : q.lowerWord ≤ l := right_le_pair _ _
  have pu : q.upperWord ≤ u := right_le_pair _ _
  intro j _
  have keyLe : q.key ≤ pair 1 (pair q.key j) := (left_le_pair q.key j).trans (right_le_pair 1 _)
  have large : q.key < CertificateSyntax.image q j := Nat.lt_succ_of_le keyLe
  refine ⟨(below_iff ..).mpr (lt_of_le_of_lt (ba.trans kr) large),
    (below_iff ..).mpr (lt_of_le_of_lt (bu.trans (ab.trans kr)) large),?_,?_⟩
  · intro i x lo
    have hv := beta_le lo.2
    exact (below_iff ..).mpr (lt_of_le_of_lt (hv.trans (pl.trans (lb.trans (inner.trans (ab.trans kr))))) large)
  · intro i x hi
    have hv := beta_le hi.2
    exact (below_iff ..).mpr (lt_of_le_of_lt (hv.trans (pu.trans (ub.trans (inner.trans (ab.trans kr))))) large)

private theorem inHeight {H k : Nat} {a : ValidArray} (ht : HeightDescent.height_l a ≤ H)
    {i j : Fin a.raw.length} (e : isAncestor a.raw k i.val j.val = true) : k<H := by
  apply Nat.lt_of_not_ge
  intro hk
  have neg := isAncestor_trimZeroRows_eq_false_of_le a.raw (Nat.le_trans ht hk) i.val j.val
  rw [a.trimmed_eq,e] at neg
  contradiction

private theorem proofLines (H : Nat) {a : ValidArray} (ht : HeightDescent.height_l a ≤ H)
    {s x y} (p : Proof a s x y) : Available (Rule H a) (fun P => P (item s x y)) := by
  let R := Rule H a
  have mono : MonotoneRule R := ruleMono H a
  refine Proof.rec (motive_1 := fun s x y _ => Available R (fun P => P (item s x y)))
    (motive_2 := fun q _ => Available R (fun P => P (CertificateSyntax.ready (encodeRequest q))))
    (motive_3 := fun x y _ => Available R (fun P => P (item .lt x y) ∨ encodeLabel x = encodeLabel y))
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ p
  · intro i j ij
    apply Available.issue
    apply Available.pure
    intro P
    exact CertificateSyntax.Rule.order (M := fullModel) (known := P) i.val j.val
      ((below_iff ..).mpr ij) ((below_iff ..).mpr j.isLt)
  · intro i
    apply Available.issue
    apply Available.pure
    intro P
    exact CertificateSyntax.Rule.bounded (M := fullModel) (known := P) i.val ((below_iff ..).mpr i.isLt)
  · intro k i j e
    have kh := inHeight ht e
    apply Available.issue
    apply Available.pure
    intro P
    exact CertificateSyntax.Rule.ancestor (M := fullModel) (known := P) k i.val j.val ((below_iff ..).mpr kh)
      ((below_iff ..).mpr i.isLt) ((below_iff ..).mpr j.isLt) ((ancestryMask_at H a kh i.isLt j.isLt).mpr e)
  · intro s x y z _ _ xy yz
    apply Available.issue
    apply Available.map _ (Available.both mono xy yz)
    intro P ⟨left,right⟩
    exact CertificateSyntax.Rule.trans (M := fullModel) (encodeKind s) (encodeLabel x) (encodeLabel y) (encodeLabel z) left right
  · intro k x y _ ih
    apply Available.issue
    apply Available.map _ ih
    intro P row
    exact CertificateSyntax.Rule.forget (M := fullModel) k (encodeLabel x) (encodeLabel y) row
  · intro q _ i j ih
    apply Available.issue
    apply Available.map _ ih
    intro P ok
    exact CertificateSyntax.Rule.prefixOrder (encodeRequest q) i.val j.val _ ok (getLower q i) ((below_iff ..).mpr j.isLt)
  · intro q _ j ih
    apply Available.issue
    apply Available.map _ ih
    intro P ok
    exact CertificateSyntax.Rule.imageBound (encodeRequest q) j.val ok ((below_iff ..).mpr j.isLt)
  · intro q _ i j k _ ih row
    apply Available.issue
    apply Available.map _ (Available.both mono ih row)
    intro P ⟨ok,e⟩
    exact CertificateSyntax.Rule.prefixRow (encodeRequest q) i.val j.val _ _ k ok (getLower q i) (getUpper q j) e
  · intro q _ i j s _ ih edge
    apply Available.issue
    apply Available.map _ (Available.both mono ih edge)
    intro P ⟨ok,e⟩
    exact CertificateSyntax.Rule.inside (encodeRequest q) i.val j.val _ _ (encodeKind s) ok (getUpper q i) (getUpper q j) e
  · intro q _ j k small _ ih row
    apply Available.issue
    apply Available.map _ (Available.both mono ih row)
    intro P ⟨ok,e⟩
    exact CertificateSyntax.Rule.boundary (encodeRequest q) j.val _ k ok (getUpper q j) ((below_iff ..).mpr small) e
  · intro q _ _ _ _ edge low weak high
    have all := Available.both mono edge (Available.both mono (Available.family mono low) (Available.both mono
      (Available.family mono weak) (Available.family mono high)))
    apply Available.issue (R := R) (Available.map _ all)
    rintro P ⟨kp,l,w,u⟩
    apply CertificateSyntax.Rule.prepare
    refine ⟨kp,vectorTotal _,vectorTotal _,?_,?_,requestSmaller _⟩
    · intro i x read
      let t : Fin q.n := ⟨i,(below_iff ..).mp read.1⟩
      have eq := (vectorEntry (fun j => encodeLabel (q.lower j)) t x).mp read.2
      exact eq ▸ l t
    · intro j x read
      let t : Fin q.m := ⟨j,(below_iff ..).mp read.1⟩
      have eq := (vectorEntry (fun j => encodeLabel (q.upper j)) t x).mp read.2
      exact eq ▸ ⟨w t,u t⟩
  · intro x y _ xy
    exact Available.map (fun _ e => Or.inl e) xy
  · intro x y eq
    exact Available.pure (fun _ => Or.inr (congrArg encodeLabel eq))

private theorem vectorTrace (H : Nat) (a : ValidArray) {xs : List Nat} (b : Built (Rule H a) xs) :
    let p := vector (fun i : Fin xs.length => xs[i.val])
    CertificateSyntax.Trace (M := fullModel) H a.raw.length (ancestryMask H a) xs.length p ∧
      ∀ v ∈ xs, CertificateSyntax.Seen (M := fullModel) p xs.length v := by
  let vals (i : Fin xs.length) := xs[i.val]
  constructor
  · intro i hi v ev
    let idx : Fin xs.length := ⟨i,(below_iff ..).mp hi⟩
    have eq := (vectorEntry vals idx v).mp ev
    rw [←eq]
    apply ruleMono H a _ (b.atIndex (ruleMono H a) i idx.isLt)
    intro u ⟨j,hj,ju⟩
    exact ⟨j.val,(below_iff ..).mpr hj,(vectorEntry vals j u).mpr ju⟩
  · intro v hv
    obtain ⟨i,hi,iv⟩ := List.mem_iff_getElem.mp hv
    exact ⟨i,(below_iff ..).mpr hi,(vectorEntry vals ⟨i,hi⟩ v).mpr iv⟩

/-- Every geometric copy certificate supplies one numerical proof table
checking all target columns and rows together. -/
theorem accepted (H : Nat) {a b : ValidArray} (ht : HeightDescent.height_l a ≤ H)
    (c : Certificate H a b) :
    CertificateSyntax.Accepted (M := fullModel) H a.raw.length (ancestryMask H a)
      b.raw.length (ancestryMask H b) := by
  let R := Rule H a
  have mono : MonotoneRule R := ruleMono H a
  let v (i : Fin b.raw.length) := encodeLabel (c.label i)
  have smaller := proofLines H ht c.decreases
  have bounds := Available.family mono (fun i => proofLines H ht (c.bounded i))
  have order (i j : Fin b.raw.length) : Available R
      (fun P => i<j → P (fact 0 (v i) (v j))) := by
    by_cases h : i<j
    · exact Available.map (fun _ proof _ => proof) (proofLines H ht (c.order i j h))
    · exact Available.pure (fun _ ij => (h ij).elim)
  have rows (k : Fin H) (i j : Fin b.raw.length) : Available R (fun P =>
      isAncestor b.raw k.val i.val j.val = true → P (fact (k.val+1) (v i) (v j))) := by
    by_cases h : isAncestor b.raw k.val i.val j.val = true
    · exact Available.map (fun _ proof _ => proof) (proofLines H ht (c.ancestry k i j h))
    · exact Available.pure (fun _ ij => (h ij).elim)
  have orders := Available.family mono fun i => Available.family mono (order i)
  have ancestors := Available.family mono fun k => Available.family mono fun i => Available.family mono (rows k i)
  obtain ⟨xs,stable,collected⟩ := Available.both mono smaller (Available.both mono bounds (Available.both mono orders ancestors))
  let p := vector (fun i : Fin xs.length => xs[i.val])
  obtain ⟨tr,seen⟩ := vectorTrace H a stable
  obtain ⟨drop,bounded,ordered,ancestry⟩ := collected (CertificateSyntax.Seen (M := fullModel) p xs.length) seen
  refine ⟨xs.length,p,vector v,encodeLabel c.bound,tr,vectorTotal v,drop,?_,?_⟩
  · intro i x iw vx
    let t : Fin b.raw.length := ⟨i,(below_iff ..).mp iw⟩
    exact (vectorEntry v t x).mp vx ▸ bounded t
  · intro i j x y iw jw vx vy
    let l : Fin b.raw.length := ⟨i,(below_iff ..).mp iw⟩
    let r : Fin b.raw.length := ⟨j,(below_iff ..).mp jw⟩
    obtain rfl := ((vectorEntry v l x).mp vx).symm
    obtain rfl := ((vectorEntry v r y).mp vy).symm
    exact ⟨fun ij => ordered l r ((below_iff ..).mp ij), fun k kh e =>
      ancestry ⟨k,(below_iff ..).mp kh⟩ l r ((ancestryMask_at H b ((below_iff ..).mp kh) l.isLt r.isLt).mp e)⟩

theorem expansionAccepted (H : Nat) (a : ValidArray) (ht : HeightDescent.height_l a ≤ H) (n : Nat)
    (changed : a.expand n ≠ a) :
    CertificateSyntax.Accepted (M := fullModel) H a.raw.length (ancestryMask H a)
      (a.expand n).raw.length (ancestryMask H (a.expand n)) :=
  (ofExpansion H a ht n changed).elim (accepted H ht)

/-- Any ancestry masks agreeing on the relevant finite rectangles can be
used by the presentation. Unused entries have no bearing on verification. -/
theorem expansionAcceptedForMasks (H : Nat) (a : ValidArray) (ht : HeightDescent.height_l a ≤ H)
    (n : Nat) (changed : a.expand n ≠ a) {source target : Nat}
    (old : ∀ k i j : Nat, k<H → i<a.raw.length → j<a.raw.length →
      (CertificateSyntax.Mark (M := fullModel) source k i j ↔ isAncestor a.raw k i j = true))
    (new : ∀ k i j : Nat, k<H → i<(a.expand n).raw.length → j<(a.expand n).raw.length →
      (CertificateSyntax.Mark (M := fullModel) target k i j ↔ isAncestor (a.expand n).raw k i j = true)) :
    CertificateSyntax.Accepted (M := fullModel) H a.raw.length source (a.expand n).raw.length target := by
  obtain ⟨s,p,l,b,trace,concl⟩ := expansionAccepted H a ht n changed
  refine ⟨s,p,l,b,?_,⟨concl.total,concl.decrease,concl.bounded,?_⟩⟩
  · intro i hi item pi
    apply genericMono (fun _ x => x) _ (trace i hi item pi)
    intro k i j kh iw jw ab
    have h := (below_iff ..).mp kh
    have t := (below_iff ..).mp iw
    have u := (below_iff ..).mp jw
    exact (old k i j h t u).mpr ((ancestryMask_at H a h t u).mp ab)
  · intro i j x y iw jw vx vy
    obtain ⟨ord,ancestry⟩ := concl.pairs i j x y iw jw vx vy
    refine ⟨ord,?_⟩
    intro k kh e
    have h := (below_iff ..).mp kh
    have t := (below_iff ..).mp iw
    have u := (below_iff ..).mp jw
    exact ancestry k kh ((ancestryMask_at H _ h t u).mpr ((new k i j h t u).mp e))

end Z2BM4.StandardCertificateTrace
