import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.CompressionColumns

/-!
# Route many incoming DAG edges into disjoint path columns

Each DAG vertex with an outgoing edge gets a copy of the compression
network. The last column sends each of its `holes` tracks into a reserved
row of the successor gadget. Its receiver decodes the old DAG vertex by
quotient and the track by remainder.

## References

Göös et al., Lemma 3 of [Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
-/

namespace TFNP.PathCompression

structure Dag (size : Nat) where
  next : Fin size → Option (Fin size)
  rank : Fin size → Nat
  increases : ∀ a b, next a = some b → rank a < rank b

structure DagPoint (size : Nat) where
  owner : Fin size
  address : ColumnPoint
  deriving DecidableEq, Repr

def dagLength (holes size : Nat) : Nat := holes*(size-1)

def trackRow {size : Nat} (holes : Nat) (owner : Fin size) (track : Nat) : Nat := holes*owner.val+track

private theorem holes_add_length {holes size : Nat} (positive : 0 < size) :
    holes + dagLength holes size = holes*size := by
  unfold dagLength
  rw [Nat.add_comm,← Nat.mul_succ,show (size-1).succ = size by omega]

private theorem trackRow_bound {holes size : Nat} (a : Fin size) (track : Nat) (index : track < holes) :
    trackRow holes a track < holes+dagLength holes size := by
  rw [holes_add_length (Nat.zero_lt_of_lt a.isLt)]
  unfold trackRow
  calc
    holes*a.val+track < holes*a.val+holes := Nat.add_lt_add_left index _
    _ = holes*(a.val+1) := (Nat.mul_succ ..).symm
    _ ≤ holes*size := Nat.mul_le_mul_left _ a.isLt

private theorem trackRow_decode {size holes : Nat} (a : Fin size) (track : Nat) (inTrack : track < holes) :
    trackRow holes a track / holes = a.val ∧ trackRow holes a track % holes = track := by
  have positive := Nat.zero_lt_of_lt inTrack
  simp [trackRow,Nat.mul_add_div positive,Nat.div_eq_of_lt inTrack,Nat.mod_eq_of_lt inTrack]

def dagSuccessor {size holes : Nat} (d : Dag size) (m : Matching holes) (p : DagPoint size) : Option (DagPoint size) :=
  let length := dagLength holes size
  match d.next p.owner with
  | none => none
  | some q =>
    if p.address.column = length ∧ p.address.row < holes then
      some ⟨q,⟨trackRow holes p.owner p.address.row,0⟩⟩
    else (nextColumn m length p.address).map fun address => ⟨p.owner,address⟩

def dagPredecessor {size holes : Nat} (d : Dag size) (m : Matching holes) (p : DagPoint size) : Option (DagPoint size) :=
  let length := dagLength holes size
  if p.address.column = 0 then
    let candidate := p.address.row/holes
    if inside : candidate < size then
      let a : Fin size := ⟨candidate,inside⟩
      if d.next a = some p.owner ∧ 0 < holes then some ⟨a,⟨p.address.row%holes,length⟩⟩ else none
    else none
  else
    if (d.next p.owner).isSome then (prevColumn m length p.address).map fun address => ⟨p.owner,address⟩ else none

def dagRank {size holes : Nat} (d : Dag size) (p : DagPoint size) : Nat :=
  d.rank p.owner*(dagLength holes size+1)+p.address.column

private theorem dagMap {size : Nat} (owner : Fin size) (p : DagPoint size) (o : Option ColumnPoint) :
    o.map (fun address => DagPoint.mk owner address) = some p ↔ o = some p.address ∧ owner = p.owner := by
  cases p
  cases o <;> simp [DagPoint.mk.injEq, and_comm]

theorem dagSuccessor_predecessor {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (edge : dagSuccessor d m p = some q) : dagPredecessor d m q = some p := by
  let length := dagLength holes size
  cases target : d.next p.owner with
  | none => simp [dagSuccessor,target] at edge
  | some dst =>
    by_cases endColumn : p.address.column = length ∧ p.address.row < holes
    · obtain rfl : DagPoint.mk dst ⟨trackRow holes p.owner p.address.row,0⟩ = q := by
        simpa only [dagSuccessor,target,length,ite_eq_left endColumn,Option.some.injEq] using edge
      have decoded := trackRow_decode p.owner p.address.row endColumn.2
      have positive := Nat.zero_lt_of_lt endColumn.2
      have same : DagPoint.mk p.owner ⟨p.address.row,length⟩ = p := by
        rcases p with ⟨_,⟨_,_⟩⟩
        simp only [DagPoint.mk.injEq,ColumnPoint.mk.injEq,true_and]
        exact endColumn.1.symm
      change (if evidence : trackRow holes p.owner p.address.row/holes < size then
        if d.next ⟨trackRow holes p.owner p.address.row/holes,evidence⟩ = some dst ∧ 0 < holes then
          some ⟨⟨trackRow holes p.owner p.address.row/holes,evidence⟩,
            ⟨trackRow holes p.owner p.address.row%holes,length⟩⟩ else none else none) = some p
      simp only [decoded.1,decoded.2,dite_eq_left p.owner.isLt,Fin.eta,target,positive,and_self,↓reduceIte,
        Option.some.injEq]
      exact same
    · have step : (nextColumn m length p.address).map (fun address => DagPoint.mk p.owner address) = some q := by
        simpa only [dagSuccessor,target,length,ite_eq_right endColumn] using edge
      obtain ⟨inside,owner⟩ := (dagMap p.owner q _).mp step
      have other : q.address.column ≠ 0 := by
        have level := (nextColumn_correct m length p.address q.address).mp inside
        omega
      have back := (columnInverse m length p.address q.address).mp inside
      have active : (d.next q.owner).isSome = true := by rw [← owner,target]; rfl
      have same : DagPoint.mk q.owner p.address = p := by cases p; exact congrArg (DagPoint.mk · _) owner.symm
      simp [dagPredecessor,other,active,back,same,length]

theorem dagPredecessor_successor {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (edge : dagPredecessor d m q = some p) : dagSuccessor d m p = some q := by
  let length := dagLength holes size
  let candidate := q.address.row/holes
  by_cases start : q.address.column = 0
  · by_cases fits : candidate < size
    · let a : Fin size := ⟨candidate,fits⟩
      by_cases edgeTo : d.next a = some q.owner ∧ 0 < holes
      · obtain rfl : DagPoint.mk a ⟨q.address.row%holes,length⟩ = p := by
          simpa only [dagPredecessor,length,candidate,a,ite_eq_left start,dite_eq_left fits,ite_eq_left edgeTo,Option.some.injEq] using edge
        have low : q.address.row%holes < holes := Nat.mod_lt _ edgeTo.2
        have joins : trackRow holes a (q.address.row%holes) = q.address.row := by
          change holes*(q.address.row/holes)+q.address.row%holes = q.address.row
          rw [Nat.add_comm]
          exact Nat.mod_add_div ..
        simp only [dagSuccessor,edgeTo.1,length,low,and_self,↓reduceIte,joins,Option.some.injEq]
        rcases q with ⟨_,⟨_,_⟩⟩
        simp only [DagPoint.mk.injEq,ColumnPoint.mk.injEq,true_and]
        exact start.symm
      · simp [dagPredecessor,start,fits,edgeTo,candidate,a] at edge
    · simp [dagPredecessor,start,fits,candidate] at edge
  · cases dst : d.next q.owner with
    | none => simp [dagPredecessor,start,dst] at edge
    | some target =>
      have step : (prevColumn m length q.address).map (fun address => DagPoint.mk q.owner address) = some p := by
        simpa only [dagPredecessor,ite_eq_right start,dst,Option.isSome_some,↓reduceIte] using edge
      obtain ⟨back,owner⟩ := (dagMap q.owner p _).mp step
      have inside := (columnInverse m length p.address q.address).mpr back
      have before := ((nextColumn_correct m _ _ _).mp inside).1
      have notLast : ¬(p.address.column = length ∧ p.address.row < holes) :=
        fun h => before.ne h.1
      simp [dagSuccessor,← owner,dst,notLast,inside,length]

theorem dagSuccessor_bounds {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (edge : dagSuccessor d m p = some q) : p.address.inGrid holes (dagLength holes size) ∧
      q.address.inGrid holes (dagLength holes size) := by
  cases target : d.next p.owner with
  | none => simp [dagSuccessor,target] at edge
  | some dst =>
    by_cases endColumn : p.address.column = dagLength holes size ∧ p.address.row < holes
    · have qEq : DagPoint.mk dst ⟨trackRow holes p.owner p.address.row,0⟩ = q := by
        simpa only [dagSuccessor,target,ite_eq_left endColumn,Option.some.injEq] using edge
      rw [← qEq]
      refine ⟨⟨endColumn.1.le,?_⟩,⟨Nat.zero_le _,?_⟩⟩
      · rw [endColumn.1,Nat.sub_self,Nat.add_zero]
        exact endColumn.2
      · simpa only [Nat.sub_zero] using trackRow_bound p.owner p.address.row endColumn.2
    · have selected : (nextColumn m (dagLength holes size) p.address).map (fun address => DagPoint.mk p.owner address) = some q := by
        simpa only [dagSuccessor,target,ite_eq_right endColumn] using edge
      exact columnBounds m _ _ _ ((dagMap p.owner q _).mp selected).1

theorem dagSuccessor_increases {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (edge : dagSuccessor d m p = some q) : dagRank (holes := holes) d p < dagRank (holes := holes) d q := by
  cases target : d.next p.owner with
  | none => simp [dagSuccessor,target] at edge
  | some dst =>
    by_cases endColumn : p.address.column = dagLength holes size ∧ p.address.row < holes
    · have qEq : DagPoint.mk dst ⟨trackRow holes p.owner p.address.row,0⟩ = q := by
        simpa only [dagSuccessor,target,ite_eq_left endColumn,Option.some.injEq] using edge
      have rise := d.increases _ _ target
      let w := dagLength holes size
      change p.address.column = w ∧ _ at endColumn
      rw [← qEq]
      change d.rank p.owner*(w+1)+p.address.column < d.rank dst*(w+1)+0
      rw [endColumn.1,Nat.add_zero]
      have scaled : (d.rank p.owner+1)*(w+1) ≤ d.rank dst*(w+1) := Nat.mul_le_mul_right _ rise
      rw [Nat.add_mul,Nat.one_mul] at scaled
      omega
    · have selected : (nextColumn m (dagLength holes size) p.address).map (fun address => DagPoint.mk p.owner address) = some q := by
        simpa only [dagSuccessor,target,ite_eq_right endColumn] using edge
      obtain ⟨next,owner⟩ := (dagMap p.owner q _).mp selected
      have column := (nextColumn_correct m _ _ _).mp next
      unfold dagRank
      rw [owner,column.2.1]
      omega

theorem forwardBlocks_recover_at_row {size holes : Nat} (d : Dag size) (m : Matching holes) (p : DagPoint size)
    (inside : p.address.inGrid holes (dagLength holes size))
    (blocked : dagSuccessor d m p = none) :
    d.next p.owner = none ∨ ∃ i : Fin (holes+1), i.val = p.address.row ∧ m.next i = none := by
  cases target : d.next p.owner with
  | none => exact Or.inl rfl
  | some dst =>
    have before : p.address.column < dagLength holes size := by
      apply lt_of_le_of_ne inside.1
      intro endColumn
      have low := inside.2
      rw [endColumn,Nat.sub_self,Nat.add_zero] at low
      simp [dagSuccessor,target,endColumn,low] at blocked
    have noColumn : nextColumn m (dagLength holes size) p.address = none := by
      have notLast : ¬(p.address.column = dagLength holes size ∧ p.address.row < holes) :=
        fun h => before.ne h.1
      simpa only [dagSuccessor,target,ite_eq_right notLast,Option.map_eq_none_iff] using blocked
    exact Or.inr (blockedColumnNext m _ p.address inside before noColumn)

theorem forwardBlocks_recover {size holes : Nat} (d : Dag size) (m : Matching holes) (p : DagPoint size)
    (inside : p.address.inGrid holes (dagLength holes size))
    (blocked : dagSuccessor d m p = none) : d.next p.owner = none ∨ ∃ i, m.next i = none :=
  (forwardBlocks_recover_at_row d m p inside blocked).imp id (fun ⟨i,_,port⟩ => ⟨i,port⟩)

end TFNP.PathCompression

namespace TFNP.PathCompression

def dagPotential {size holes : Nat} (d : Dag size) (p : DagPoint size) : Nat :=
  d.rank p.owner*(dagLength holes size+1)+min p.address.column (dagLength holes size)

theorem dagPotential_bound {size holes : Nat} (d : Dag size) (cap : Nat)
    (height : ∀ a, d.rank a ≤ cap) (p : DagPoint size) :
    dagPotential (holes := holes) d p ≤ cap*(dagLength holes size+1)+dagLength holes size :=
  Nat.add_le_add (Nat.mul_le_mul_right _ (height _)) (min_le_right ..)

theorem dagPotential_increases {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (edge : dagSuccessor d m p = some q) : dagPotential (holes := holes) d p < dagPotential (holes := holes) d q := by
  have inside := dagSuccessor_bounds d m p q edge
  have first := inside.1.1
  have second := inside.2.1
  simpa only [dagPotential,dagRank,min_eq_left first,min_eq_left second] using dagSuccessor_increases d m p q edge

theorem dagSink_edge_of_stopped {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (arrives : dagSuccessor d m p = some q) (stopped : d.next q.owner = none) :
    d.next p.owner = some q.owner := by
  cases chosen : d.next p.owner with
  | none => simp [dagSuccessor,chosen] at arrives
  | some u =>
    by_cases last : p.address.column = dagLength holes size ∧ p.address.row < holes
    · have qEq : DagPoint.mk u ⟨trackRow holes p.owner p.address.row,0⟩ = q := by
        simpa only [dagSuccessor,chosen,ite_eq_left last,Option.some.injEq] using arrives
      exact congrArg (some ∘ DagPoint.owner) qEq
    · have edge : (nextColumn m (dagLength holes size) p.address).map (fun address => DagPoint.mk p.owner address) = some q := by
        simpa only [dagSuccessor,chosen,ite_eq_right last] using arrives
      have owner := ((dagMap p.owner q _).mp edge).2
      rw [owner,stopped] at chosen
      cases chosen

theorem dagSink_recovery_at_row {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (arrives : dagSuccessor d m p = some q) (terminal : dagSuccessor d m q = none) :
    (d.next p.owner = some q.owner ∧ d.next q.owner = none) ∨
      ∃ i : Fin (holes+1), i.val = q.address.row ∧ m.next i = none := by
  have safe := (dagSuccessor_bounds d m p q arrives).2
  rcases forwardBlocks_recover_at_row d m q safe terminal with stopped | matching
  · exact Or.inl ⟨dagSink_edge_of_stopped d m p q arrives stopped,stopped⟩
  · exact Or.inr matching

theorem dagSink_recovery {size holes : Nat} (d : Dag size) (m : Matching holes) (p q : DagPoint size)
    (arrives : dagSuccessor d m p = some q) (terminal : dagSuccessor d m q = none) :
    (d.next p.owner = some q.owner ∧ d.next q.owner = none) ∨ ∃ i, m.next i = none :=
  (dagSink_recovery_at_row d m p q arrives terminal).imp id (fun ⟨i,_,port⟩ => ⟨i,port⟩)

theorem dagRoot_predecessor {size holes : Nat} (d : Dag size) (m : Matching holes) (seed : Fin size)
    (first : seed.val = 0) : dagPredecessor d m ⟨seed,0,0⟩ = none := by
  have decoded : (0 : Nat)/holes < size := by rw [Nat.zero_div,← first]; exact seed.isLt
  have eq : (⟨0/holes,decoded⟩ : Fin size) = seed := Fin.ext (by simp [first])
  have notLoop : d.next seed ≠ some seed := by
    intro h
    exact (Nat.lt_irrefl _) (d.increases _ _ h)
  change (if h : 0/holes < size then
    if d.next ⟨0/holes,h⟩ = some seed ∧ 0 < holes then
      some (DagPoint.mk ⟨0/holes,h⟩ ⟨0%holes,dagLength holes size⟩) else none else none) = none
  rw [dite_eq_left decoded,eq]
  simp [notLoop]

end TFNP.PathCompression
