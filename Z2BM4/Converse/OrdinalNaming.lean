import Z2BM4.Converse.OrdinalTypes

/-! Numerical naming of coded ordinal types from a single object-language
recognition formula. A name is tested at the point of a well-order, with its
field, relation, and fixed parameters available. -/
namespace Z2BM4.OrdinalNaming
open YesMetaZFC.Logic FirstOrder Item1SchemaChallenge
open DiagramFormula (N S NT)
open DiagramColumns (Num Real member column)
open OrdinalChart (Code IsWellOrder)
open OrdinalTypes (Label OrdType typeOf)
universe u
variable {M : Structure.{0,0,0,u} sig} {F : SortContext sig}
private abbrev STerm := DiagramFormula.ST

/-- The free slots (newest first) are the numerical name, point, field,
order, and fixed global parameters. -/
abbrev FormulaOf (F : SortContext sig) := OpenFormula sig (N::N::S::S::F)

def At (φ : FormulaOf F) (η : Env M [] F) (i : Num M) (l : Label M) : Prop :=
  φ.satisfies (((((η.pushFree (sort := S) l.code.order).pushFree
    (sort := S) l.code.field).pushFree (sort := N) l.point).pushFree (sort := N) i))

private def globals (η : Env M B G) (ρ : VariableRenaming F G) : Env M [] F :=
  ⟨Assignment.empty,fun p => η.freeVal (ρ p)⟩

private def app (φ : FormulaOf F) (ρ : VariableRenaming F G) (i a : NT B G)
    (af ao : STerm B G) : Formula sig B G :=
  let free : VariableSubstitution sig (N::N::S::S::F) B G := fun v => match v with
    | .here => i | .there .here => a | .there (.there .here) => af
    | .there (.there (.there .here)) => ao | .there (.there (.there (.there p))) => .fvar (ρ p)
  let bound : VariableSubstitution sig [] B G := fun v => nomatch v
  φ.substitute (.map bound free)

private theorem app_read (φ : FormulaOf F) (ρ : VariableRenaming F G) (i a : NT B G)
    (af ao : STerm B G) (η : Env M B G) :
    (app φ ρ i a af ao).satisfies η ↔ φ.satisfies (((((globals η ρ).pushFree (sort := S) (ao.eval η)).pushFree
      (sort := S) (af.eval η)).pushFree (sort := N) (a.eval η)).pushFree (sort := N) (i.eval η)) := by
  rw [app,Formula.satisfies_substitute]
  apply Iff.of_eq
  apply congrArg (fun e => φ.satisfies e)
  apply Env.ext
  · intro _ p; cases p
  · intro sort p
    cases p with
    | here => rfl
    | there q =>
      cases q with
      | here => rfl
      | there q =>
        cases q with
        | here => rfl
        | there q =>
          cases q with
          | here => rfl
          | there z => cases sort <;> rfl

private abbrev bv {B F : SortContext sig} {s} (i : Variable B s) : Term sig B F s := .bvar i
private abbrev fv {B F : SortContext sig} {s} (i : Variable F s) : Term sig B F s := .fvar i
private abbrev memAt (x : NT B F) (P : STerm B F) : Formula sig B F :=
  .rel () (.cons x (.cons P .nil))
private abbrev point {B F : SortContext sig} : NT (N::S::S::B) F := bv .here
private abbrev field {B F : SortContext sig} : STerm (N::S::S::B) F := bv (.there .here)
private abbrev order {B F : SortContext sig} : STerm (N::S::S::B) F := bv (.there (.there .here))

private def someLabel (φ : Formula sig (N::S::S::B) G) : Formula sig B G :=
  .existsE S <| .existsE S <| .existsE N <| .conj (OrdinalChart.wellOrderAt field order)
    (.conj (memAt point field) φ)

private def pushLabel (η : Env M B G) (l : Label M) : Env M (N::S::S::B) G :=
  (((η.pushBound (sort := S) l.code.order).pushBound (sort := S) l.code.field).pushBound (sort := N) l.point)

private theorem someLabel_read (φ : Formula sig (N::S::S::B) G) (η : Env M B G) :
    (someLabel φ).satisfies η ↔ ∃ l : Label M, φ.satisfies (pushLabel η l) := by
  simp only [someLabel,Formula.satisfies,OrdinalChart.wellOrder_read]
  exact ⟨fun ⟨o,f,i,wo,fi,yes⟩ => ⟨⟨⟨f,o⟩,wo,i,fi⟩,yes⟩,
    fun ⟨l,yes⟩ => ⟨l.code.order,l.code.field,l.point,l.wellOrder,l.inField,yes⟩⟩

private abbrev skipTwo {F : SortContext sig} : VariableRenaming F (N::N::F) := fun p => .there (.there p)
private abbrev ix {B F : SortContext sig} : NT B (N::N::F) := fv .here
private abbrev jx {B F : SortContext sig} : NT B (N::N::F) := fv (.there .here)

private def equalNames (φ : FormulaOf F) : OpenFormula sig (N::N::F) :=
  someLabel (.conj (app φ skipTwo ix point field order) (app φ skipTwo jx point field order))

private def smallerNames (φ : FormulaOf F) : OpenFormula sig (N::N::F) :=
  someLabel <| .conj (app φ skipTwo jx point field order) <| .existsE N <| .conj
    (OrdinalChart.ltAt (field.weakenBound N) (order.weakenBound N) (bv .here) (point.weakenBound N))
    (app φ skipTwo ix (bv .here) (field.weakenBound N) (order.weakenBound N))

private theorem eraseSlots (η : Env M [] F) (i j : Num M) (l : Label M) :
    globals (pushLabel ((η.pushFree j).pushFree i) l) skipTwo = η := by
  apply Env.ext
  · intro _ v; cases v
  · intro _ v; rfl

private theorem equalNames_read (φ : FormulaOf F) (η : Env M [] F) (i j : Num M) :
    (equalNames φ).satisfies ((η.pushFree j).pushFree i) ↔ ∃ l : Label M, At φ η i l ∧ At φ η j l := by
  rw [equalNames,someLabel_read]
  apply exists_congr
  intro l
  simp only [Formula.satisfies,app_read,eraseSlots]
  rfl

private theorem smallerNames_read (φ : FormulaOf F) (η : Env M [] F) (i j : Num M) :
    (smallerNames φ).satisfies ((η.pushFree j).pushFree i) ↔
      ∃ l : Label M, At φ η j l ∧ ∃ (z : Num M) (zl : l.code.lt z l.point),
        At φ η i ⟨l.code,l.wellOrder,z,zl.1⟩ := by
  rw [smallerNames,someLabel_read]
  apply exists_congr
  intro l
  simp only [Formula.satisfies,app_read,OrdinalChart.lt_read,Term.eval_weakenBound,eraseSlots]
  have under (z : Num M) : globals ((pushLabel ((η.pushFree j).pushFree i) l).pushBound (sort := N) z) skipTwo = η :=
    eraseSlots η i j l
  simp only [under]
  exact and_congr Iff.rfl (exists_congr fun _ => ⟨fun ⟨zl,yes⟩ => ⟨zl,yes⟩,fun ⟨zl,yes⟩ => ⟨zl,yes⟩⟩)

private abbrev skipFive {F : SortContext sig} : VariableRenaming F (N::N::S::S::S::F) :=
  fun p => .there (.there (.there (.there (.there p))))

private def chartTest (φ : FormulaOf F) : OpenFormula sig (N::N::S::S::S::F) :=
  .conj (memAt jx (fv (.there (.there .here)))) (app φ skipFive jx ix
    (fv (.there (.there (.there .here)))) (fv (.there (.there (.there (.there .here))))))

private def chartParams (η : Env M [] F) (domain : Real M) (W : Code M) : Env M [] (S::S::S::F) :=
  ((η.pushFree (sort := S) W.order).pushFree (sort := S) W.field).pushFree (sort := S) domain

private theorem chartTest_read (φ : FormulaOf F) (η : Env M [] F) (domain : Real M)
    (l : Label M) (n : Num M) :
    (chartTest φ).satisfies (((chartParams η domain l.code).pushFree n).pushFree l.point) ↔
      member n domain ∧ At φ η n l := by
  simp only [chartTest,Formula.satisfies,app_read]
  have cut : globals (((chartParams η domain l.code).pushFree n).pushFree l.point) skipFive = η := by
    apply Env.ext
    · intro _ v; cases v
    · intro _ v; rfl
  rw [cut]
  rfl

private theorem representative (hM : Theory.Models M Z2) (t : OrdType hM) :
    ∃ l : Label M, typeOf hM l = t := Quotient.exists_rep t

/-- A numerical recognition formula builds the equivalence and comparison
graphs, the canonical name order, and the match graph for each well-order.
The input only specifies which type is recognized and its uniqueness. -/
theorem canonical (hM : Theory.Models M Z2) (φ : FormulaOf F) (η : Env M [] F)
    (raw : Num M → OrdType hM → Prop)
    (read : ∀ n l, At φ η n l ↔ raw n (typeOf hM l))
    (unique : ∀ {n s t}, raw n s → raw n t → s=t) :
    ∃ A : FirstGap.Names M (OrdType hM) (OrdinalTypes.lt hM), A.denotes = raw ∧
      (∀ t, A.named t ↔ ∃ n, raw n t) ∧ OrdinalTypes.NamesOnCharts hM A ∧
      ∀ i j t, member i A.order.field → member j A.order.field → A.denotes i t → A.denotes j t → i=j := by
  obtain ⟨E,e⟩ := FirstGap.graphOfFormula hM (equalNames φ) η
  obtain ⟨L,l⟩ := FirstGap.graphOfFormula hM (smallerNames φ) η
  have eqRead (i j) : column E i j ↔ ∃ t, raw i t ∧ raw j t := by
    apply ((e _ _).trans (equalNames_read φ η i j)).trans
    constructor
    · rintro ⟨a,ai,aj⟩
      exact ⟨typeOf hM a,(read _ _).mp ai,(read _ _).mp aj⟩
    · rintro ⟨t,ti,tj⟩
      obtain ⟨a,rfl⟩ := representative hM t
      exact ⟨a,(read _ _).mpr ti,(read _ _).mpr tj⟩
  have ltRead {i j s t} (ri : raw i s) (rj : raw j t) : column L i j ↔ OrdinalTypes.lt hM s t := by
    apply ((l _ _).trans (smallerNames_read φ η i j)).trans
    constructor
    · rintro ⟨b,jb,x,xb,ix⟩
      have sx := unique ri ((read _ _).mp ix)
      have tb := unique rj ((read _ _).mp jb)
      rw [sx,tb]
      exact (OrdinalTypes.points_compare hM b.code b.wellOrder xb.1 b.inField).mp xb
    · obtain ⟨a,rfl⟩ := representative hM s
      obtain ⟨b,rfl⟩ := representative hM t
      rintro ⟨x,xb,iso⟩
      let xLabel : Label M := ⟨b.code,b.wellOrder,x,xb.1⟩
      have ax : typeOf hM a = typeOf hM xLabel := (OrdinalTypes.type_eq hM).mpr iso
      exact ⟨b,(read _ _).mpr rj,x,xb,(read i xLabel).mpr (ax ▸ ri)⟩
  obtain ⟨A,names,range,sep,_⟩ := FirstGap.canonicalNames hM raw unique E L eqRead (fun p q => ltRead p q)
  refine ⟨A,names,range,?_,fun i j t fi fj => names ▸ sep i j t fi fj⟩
  apply OrdinalTypes.namesOnChartsOfFormula hM A (S::S::S::F) (chartTest φ) (chartParams η A.order.field)
  intro W wo i fi n
  rw [names]
  exact (chartTest_read φ η A.order.field ⟨W,wo,i,fi⟩ n).trans
    (and_congr Iff.rfl (read n ⟨W,wo,i,fi⟩))

/-- There is a first type without a raw name. Its upper endpoint is the
first named type above it, or the formal top if no such name exists. -/
theorem gapFromFormula (hM : Theory.Models M Z2) (φ : FormulaOf F) (η : Env M [] F)
    (raw : Num M → OrdType hM → Prop)
    (read : ∀ n l, At φ η n l ↔ raw n (typeOf hM l))
    (unique : ∀ {n s t}, raw n s → raw n t → s=t) :
    let named t := ∃ n, raw n t
    ∃ a, ¬ named a ∧ (∀ t, OrdinalTypes.lt hM t a → named t) ∧
      ((∀ t, named t ↔ OrdinalTypes.lt hM t a) ∨ ∃ b, named b ∧ OrdinalTypes.lt hM a b ∧
        ∀ t, OrdinalTypes.lt hM t b → (named t ↔ OrdinalTypes.lt hM t a)) := by
  obtain ⟨A,_,range,graphs,sep⟩ := canonical hM φ η raw read unique
  simpa only [← range] using OrdinalTypes.gapEndpoints hM A graphs sep

end Z2BM4.OrdinalNaming
