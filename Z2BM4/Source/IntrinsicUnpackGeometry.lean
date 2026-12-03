import Z2BM4.Source.IntrinsicExpose

namespace Item1IntrinsicUnpackGeometry

open YesMetaZFC.BMS StabilityFrame Item1Reduction.Copy Item1IntrinsicGeometry

open Item1RankedReference (copyColumn)

open Item1IntrinsicExpose (Route)

structure Opened (w : World) (row marker token grade : Nat) where
  world : World
  down : GeneratedStrictDescent world.matrix w.matrix
  beyond : w.active ≤ world.active
  map : Nat → Nat
  atToken : map token = world.active
  labels : ∀ i < w.active, world.labels i = w.labels i
  parents : ∀ i < w.active, ∀ k, parent k world.matrix.val.raw i = parent k w.matrix.val.raw i
  mapLabel : ∀ i < w.active, world.labels (map i) = w.labels i
  mapEdge : ∀ {k i j}, j < w.active → isAncestor w.matrix.val.raw k i j = true →
    isAncestor world.matrix.val.raw k (map i) (map j) = true
  incoming : ∀ {k i}, k < row → isAncestor w.matrix.val.raw k i w.active = true →
    isAncestor world.matrix.val.raw k i world.active = true
  room : world.active + (grade+2) ≤ world.matrix.val.raw.length
  /-- The actual terminal expansion determines how physical slot names move. -/
  array : ValidArray
  expansion : ExpansionContext array
  atMarker : expansion.parentColumn = marker
  atUse : expansion.lastIndex = w.active
  relocation : map = copyColumn expansion 1

private theorem columnSlot {a : ValidArray} (c : ExpansionContext a) (i : Nat) (hi : i < c.lastIndex) :
    ∃ v : Slot c, place c 0 v = i ∧ ∀ j, place c j v = copyColumn c j i := by
  by_cases outer : i < c.parentColumn
  · exact ⟨.inl ⟨i,outer⟩, rfl, fun _ => by simp [copyColumn,place,outer]⟩
  · let u : Fin c.blockLength := ⟨i - c.parentColumn,by unfold ExpansionContext.blockLength; omega⟩
    exact ⟨.inr u,by simp [place,u,Nat.add_sub_of_le (Nat.le_of_not_gt outer)] ,
      fun _ => by simp [copyColumn,place,u,outer]⟩

private theorem labelCopied {a : ValidArray} (c : ExpansionContext a) (cols : Nat → Nat)
    (i : Nat) (hi : i < c.lastIndex) :
    Item1CopiedOpening.copyColumns c cols (copyColumn c 1 i) = cols i := by
  obtain ⟨s,src,dst⟩ := columnSlot c i hi
  obtain ⟨_,_,path,read,eq⟩ := Item1CopiedOpening.readCopiedColumn c (Nat.le_refl 1) s [] rfl cols
  cases Option.some.inj path
  cases Option.some.inj read
  rwa [dst,src] at eq

private theorem edgeCopied {w row addr grade} {p : Pivot w row addr} (s : CallSite p grade)
    {k i j} (within : j < w.active) (edge : isAncestor w.matrix.val.raw k i j = true) :
    isAncestor s.successor.matrix.val.raw k (copyColumn s.copy 1 i) (copyColumn s.copy 1 j) = true := by
  have old := s.successorEdge within edge
  by_cases outer : j < s.copy.parentColumn
  · simpa only [copyColumn,if_pos (Nat.lt_trans (isAncestor_lt edge) outer),if_pos outer] using old
  obtain ⟨v,src,dst⟩ := columnSlot s.copy i (s.atUse ▸ Nat.lt_trans (isAncestor_lt edge) within)
  let t : Fin s.copy.blockLength := ⟨j-s.copy.parentColumn,by
    unfold ExpansionContext.blockLength
    rw [s.atUse]
    omega⟩
  have zero : s.copy.copyPosition 0 t.val = j := by
    simp [t,Nat.add_sub_of_le (Nat.le_of_not_gt outer)]
  have copied := ancestry_in_copy s.copy (grade+2) ⟨1,by omega⟩ k v t
  rw [src,zero,dst] at copied
  change isAncestor (w.prepared.val.expand (grade+2)).raw k (copyColumn s.copy 1 i) (copyColumn s.copy 1 j) = true
  simpa only [copyColumn,if_neg outer,t] using copied.symm.trans old

private def atPivot {w row addr token} (p : Pivot w row addr)
    (registered : isAncestor w.matrix.val.raw row p.binder token = true)
    (before : token < w.active) (grade : Nat) : Opened w row p.binder token grade := by
  let s := enter p (grade+1)
  have mt : s.copy.parentColumn < token := s.atTarget ▸ isAncestor_lt registered
  let t : Fin s.copy.blockLength := ⟨token-s.copy.parentColumn,by
    unfold ExpansionContext.blockLength
    rw [s.atUse]
    omega⟩
  let world : World := ⟨s.successor.matrix,s.successor.labels,s.copy.copyPosition 1 t.val,
    s.copy.copyPosition_lt_length (by omega) t.isLt⟩
  have activeEq : world.active = s.successor.active + t.val := by
    simp [world,CallSite.successor,CallSite.worldAt,ExpansionContext.copyPosition]
  have tip : copyColumn s.copy 1 token = world.active := by
    simp [copyColumn,Nat.not_lt_of_le (Nat.le_of_lt mt),world,t]
  have origin : copyColumn s.copy 1 p.binder = s.successor.active := by
    simp only [copyColumn,← s.atTarget,Nat.lt_irrefl,if_false,Nat.sub_self]
    rfl
  refine ⟨world,s.down,by rw [activeEq,s.successorActive]; omega,copyColumn s.copy 1,tip,
    fun _ old => s.successorLabel old,fun _ old k => s.successorParent old k,
    fun i old => labelCopied s.copy w.labels i (s.atUse ▸ old),fun older old => edgeCopied s older old,?_,?_,
    _,s.copy,s.atTarget,s.atUse,rfl⟩
  · intro k i low edge
    have arrived := (s.operandAtEntry low edge rfl).1
    have hop := edgeCopied s before (isAncestor_of_lt_row low registered)
    rw [origin,tip] at hop
    exact isAncestor_trans arrived hop
  · have room := s.laterRoom (j := 1) (by omega)
    rw [s.laterActive] at room
    simp only [Nat.one_mul,show grade+1+2-1=grade+2 by omega] at room
    change world.active + (grade+2) ≤ s.successor.matrix.val.raw.length
    rw [activeEq,s.successorActive]
    exact Nat.le_trans (Nat.add_le_add_right (Nat.add_le_add_left (Nat.le_of_lt t.isLt) _) _) room

private theorem fromRoute {w final : World} {row marker token grade}
    (route : Route row marker grade w final) (registered : isAncestor w.matrix.val.raw row marker token = true)
    (before : token < w.active) : Nonempty (Opened w row marker token grade) := by
  induction route with
  | invoke p eq => subst marker; exact ⟨atPivot p registered before grade⟩
  | @prepare w H addr final p above _ _ ih =>
    let peel := enter p 0
    have old {i} (h : i < w.active) : i < peel.successor.active := peel.successorActive ▸ h
    obtain ⟨tail⟩ := ih (peel.successorEdge before registered) (old before)
    refine ⟨⟨tail.world,tail.down.trans peel.down,peel.successorActive ▸ tail.beyond,
      tail.map,tail.atToken,?_,?_,?_,?_,?_,tail.room,
      _,tail.expansion,tail.atMarker,tail.atUse.trans peel.successorActive,tail.relocation⟩⟩
    · intro i h; exact (tail.labels i (old h)).trans (peel.successorLabel h)
    · intro i h k; exact (tail.parents i (old h) k).trans (peel.successorParent h k)
    · intro i h; exact (tail.mapLabel i (old h)).trans (peel.successorLabel h)
    · intro k i j h edge
      exact tail.mapEdge (old h) (peel.successorEdge h edge)
    · intro k i low edge
      exact tail.incoming low (peel.operandAtEntry (Nat.lt_of_lt_of_le low above) edge rfl).1

/-- Select the expansion sequence from the inherited placement. The caller
may be younger than the packed token. Both original and relocated addresses
refer to the same logical heap records, including all nested capture edges. -/
noncomputable def fromEdge (wf : WellFounded GeneratedStrictDescent) (w : World) {row marker token : Nat}
    (live : isAncestor w.matrix.val.raw row marker w.active = true)
    (registered : isAncestor w.matrix.val.raw row marker token = true)
    (before : token < w.active) (grade : Nat) : Opened w row marker token grade :=
  Classical.choice (fromRoute (Item1IntrinsicExpose.callRoute wf w live grade) registered before)

end Item1IntrinsicUnpackGeometry
