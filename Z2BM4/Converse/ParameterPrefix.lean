import Z2BM4.Converse.TupleOrder
import Z2BM4.Converse.ParameterBlocks

/-! Combining least parameter diagrams along an interval in a model of Z₂.
The list may have nonstandard length and its graph may omit unpinned entries. -/
namespace Z2BM4.ParameterPrefix
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real below column columnAt)
open OrdinalTypes (OrdType)
open OrdinalChart (Code)
open PositiveDiagram (Predicates)
open TupleOrder (Least value)

universe u
variable {M : Structure.{0,0,0,u} sig} (hM : Theory.Models M Z2)

def Includes (δ : OrdType hM) (u : Real M) (w₁ : Num M) (t : Real M) (w : Num M) : Prop :=
  ∀ i, below i w₁ → ∃ j, below j w ∧ value hM δ u i = value hM δ t j

def Merge (δ : OrdType hM) (P : Predicates h F) (η : Env M [] F) : Prop :=
  ∀ {w₁ c₁ u w₂ c₂ v}, Least P η w₁ c₁ u → Least P η w₂ c₂ v →
    ∃ w c t, Least P η w c t ∧ Includes hM δ u w₁ t w ∧ Includes hM δ v w₂ t w

/-- Keeping the same value of a distinguished coordinate also keeps the
initial-segment isomorphism to the designated point of the parameter chart. -/
theorem includedCoordinate (δ : OrdType hM) {P : Predicates h F} {η : Env M [] F}
    {t u : Real M} {w₁ c₁ w c i : Num M} (least : Least P η w c t)
    (inc : Includes hM δ u w₁ t w) {A : Code M} {a : Num M}
    (old : LeastNames.Coordinate (DiagramKey.allowed P) η c₁ w₁ i u A a) :
    ∃ j, LeastNames.Coordinate (DiagramKey.allowed P) η c w j t A a := by
  obtain ⟨iw,_,B,b,lb,ba⟩ := old
  obtain ⟨j,jw,eq⟩ := inc i iw
  obtain ⟨C,d,ld⟩ := TupleOrder.complete hM least.1 j jw
  rw [TupleOrder.value_label hM δ lb,TupleOrder.value_label hM δ ld] at eq
  exact ⟨j,jw,least,C,d,ld,((OrdinalTypes.type_eq hM).mp eq).symm hM |>.trans hM ba⟩

/-- At width zero every real realizes the empty masks, irrespective of its
unused chart columns. -/
theorem emptyLeast (hM : Theory.Models M Z2) (P : Predicates h F) (η : Env M [] F) (t : Real M) :
    ∃ c, Least P η (DiagramColumns.zero M) c t := by
  let z := DiagramColumns.zero M
  let masks : Fin h → Num M := fun _ => z
  let c := PositiveDiagram.key z z masks masks
  refine ⟨c, (CodedLeastTuple.valid_read .here _ (DiagramKey.inputs η z c) t).mpr ⟨?_,?_⟩,?_⟩
  · apply (DiagramKey.atKey hM P η z z masks masks t).mpr
    intro i hi
    rw [DiagramKey.assigned_width] at hi
    exact (DiagramColumns.below_zero hM i hi).elim
  · exact fun i hi => (DiagramColumns.below_zero hM i hi).elim
  · exact fun _ _ i hi => (DiagramColumns.below_zero hM i hi).elim

private abbrev fv {B F : SortContext sig} {s} (i : Variable F s) : Term sig B F s := .fvar i
private abbrev bv {B F : SortContext sig} {s} (i : Variable B s) : Term sig B F s := .bvar i

def leastAt (P : Predicates h F) (ρ : VariableRenaming F G) (w c : NT B G) (t : DiagramFormula.ST B G) :
    Formula sig B G :=
  let sub : VariableSubstitution sig (N::N::F) B G := fun v => match v with
    | .here => w | .there k => match k with | .here => c | .there j => fv (ρ j)
  let arg : VariableSubstitution sig [S] B G := fun i => match i with | .here => t
  (CodedLeastTuple.leastAt .here (DiagramKey.allowed P)).substitute (.map arg sub)

theorem leastAt_read (P : Predicates h F) (ρ : VariableRenaming F G) (w c : NT B G) (t : DiagramFormula.ST B G)
    (ξ : Env M B G) :
    (leastAt P ρ w c t).satisfies ξ ↔ Least P (LeastRealization.params ξ ρ) (w.eval ξ) (c.eval ξ) (t.eval ξ) := by
  rw [leastAt,Formula.satisfies_substitute]
  apply Iff.trans _ (CodedLeastTuple.least_read .here (DiagramKey.allowed P)
    (DiagramKey.inputs (LeastRealization.params ξ ρ) (w.eval ξ) (c.eval ξ)) (t.eval ξ))
  apply Iff.of_eq
  apply congrArg (fun e => (CodedLeastTuple.leastAt .here (DiagramKey.allowed P)).satisfies e)
  apply Env.ext
  · intro _ p; cases p with | here => rfl | there p => cases p
  · intro _ p; cases p with | here => rfl | there p => cases p <;> rfl

private abbrev Params (F : SortContext sig) := N::N::S::S::S::F
private abbrev glob : VariableRenaming F (Params F) := fun p => .there (.there (.there (.there (.there p))))

/-- At stage k a single least tuple supplies the parameters seen below k. -/
private def stage (P : Predicates h F) : OpenFormula sig (Params F) :=
  .existsE N <| .existsE N <| .existsE S <|
  .conj (leastAt P glob (bv (.there (.there .here))) (bv (.there .here)) (bv .here)) <|
  .forallE N <| .imp (DiagramColumns.belowAt (bv .here) (fv .here)) <|
  .imp (DiagramColumns.belowAt (bv .here) (fv (.there .here))) <|
  .forallE N <| .imp (columnAt (fv (.there (.there .here))) (bv (.there .here)) (bv .here)) <|
  .existsE N <| LeastNames.coordinateAt (DiagramKey.allowed P) glob
    (bv (.there (.there (.there (.there .here))))) (bv (.there (.there (.there (.there (.there .here))))))
    (bv .here) (bv (.there (.there (.there .here)))) (fv (.there (.there (.there .here))))
    (fv (.there (.there (.there (.there .here))))) (bv (.there .here))

private def args (η : Env M [] F) (A : Code M) (g : Real M) (n : Num M) :=
  ((((η.pushFree (sort := S) A.order).pushFree (sort := S) A.field).pushFree (sort := S) g).pushFree (sort := N) n)

private def Covered (P : Predicates h F) (η : Env M [] F) (A : Code M) (g : Real M) (n k : Num M) :=
  ∃ w c t, Least P η w c t ∧ ∀ i, below i k → below i n → ∀ p, column g i p →
    ∃ j, LeastNames.Coordinate (DiagramKey.allowed P) η c w j t A p

private theorem stage_read (P : Predicates h F) (η : Env M [] F) (A : Code M) (g : Real M) (n k : Num M) :
    (stage P).satisfies ((args η A g n).pushFree k) ↔ Covered P η A g n k := by
  let θ : Env M [] F := ⟨Assignment.empty,η.freeVal⟩
  have eq : θ = η := Env.ext (fun v => nomatch v) (fun _ => rfl)
  simp only [stage,Formula.satisfies,leastAt_read,DiagramColumns.below_read,DiagramColumns.column_read,
    LeastNames.coordinate_read]
  change Covered P θ A g n k ↔ Covered P η A g n k
  rw [eq]

/-- One least realization contains all the named parameters of an internally
finite tuple. Every specified parameter keeps its original position in A. -/
theorem collect (δ : OrdType hM) (P : Predicates h F) (η : Env M [] F) (merge : Merge hM δ P η)
    (A : Code M) (g : Real M) (n : Num M)
    (single : ∀ i, below i n → ∀ {p q}, column g i p → column g i q → p=q)
    (named : ∀ i, below i n → ∀ p, column g i p → ∃ name, LeastNames.Denotes (DiagramKey.allowed P) η name A p) :
    ∃ w c t, Least P η w c t ∧ ∀ i, below i n → ∀ p, column g i p →
      ∃ j, LeastNames.Coordinate (DiagramKey.allowed P) η c w j t A p := by
  suffices Closed : Covered P η A g n n from by
    obtain ⟨w,c,t,least,covers⟩ := Closed
    exact ⟨w,c,t,least,fun i hi => covers i hi hi⟩
  apply DiagramColumns.inductionOnFormula hM (stage P) (args η A g n) (Covered P η A g n)
    (stage_read P η A g n) _ _ n
  · obtain ⟨c,least⟩ := emptyLeast hM P η g
    exact ⟨_,c,g,least,fun i hi => (DiagramColumns.below_zero hM i hi).elim⟩
  · rintro k ⟨w,c,t,lt,covers⟩
    by_cases e : below k n ∧ ∃ p, column g k p
    · obtain ⟨kn,p,kp⟩ := e
      obtain ⟨_,_,_,c₁,w₁,i₁,u,_,coord⟩ := named k kn p kp
      obtain ⟨w',c',t',least,inc₀,inc₁⟩ := merge lt coord.2.1
      refine ⟨w',c',t',least,fun i hi hn q iq => ?_⟩
      rcases (DiagramColumns.below_succ hM i k).mp hi with ik | rfl
      · obtain ⟨j,hj⟩ := covers i ik hn q iq
        exact includedCoordinate hM δ least inc₀ hj
      · obtain rfl := single i kn kp iq
        exact includedCoordinate hM δ least inc₁ coord
    · refine ⟨w,c,t,lt,fun i hi hn q iq => ?_⟩
      rcases (DiagramColumns.below_succ hM i k).mp hi with ik | rfl
      · exact covers i ik hn q iq
      · exact (e ⟨hn,q,iq⟩).elim

end Z2BM4.ParameterPrefix
