import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantCapacity
import TFNP.Reductions.LinearFixpointToEndOfLine.PivotSchedule

/-! # Capacity bounds for the pivot schedule and its determinant kernel -/

namespace TFNP.LinearSystem

set_option ptime.aara.maxSizeDegree 2
ptime_source_fold_profile scheduledPivotSearch for certifiedSchedule at flatTick as scheduleDet
ptime_source_fold_profile scheduledPivotSearch for certifiedSchedule at scanPivot as schedulePivot

open PTime SourceMeasurement

private def encodedPositions (xs : List Nat) : Nat :=
  (certifiedSchedule_graph.sourceFold.type14.value xs).size

private def encodedCell (x : Cell) : Nat :=
  (certifiedSchedule_graph.sourceFold.type18.value x).size

private theorem positionSize_eq (xs : List Nat) : encodedPositions xs = birdPositionSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + ((1 + natBits x) + (encodedPositions xs + 0)) = 2 + natBits x + birdPositionSize xs
    omega

private theorem cellSize_eq (x : Cell) : encodedCell x = birdCellSize x := by
  rcases x with ⟨i,j,a⟩
  change 1 + ((1 + natBits i) + ((1 + ((1 + natBits j) + ((1 + intBits a) + 0))) + 0)) =
    5 + natBits i + natBits j + intBits a
  omega

private theorem tableSize_eq (xs : List Cell) : scheduleDet.accumulatorSize xs = birdTableSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + (encodedCell x + (scheduleDet.accumulatorSize xs + 0)) =
      1 + birdCellSize x + birdTableSize xs
    rw [cellSize_eq, ih]
    omega

private theorem pivotDetLayout : BirdFoldModel scheduleDet := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, tableSize_eq, ?_, scheduleDet_arg2_bits_le, ?_⟩
  · intro input
    change birdPositionSize input.1 ≤ encodedPositions input.1 + (_ + (_ + (_ + (_ + 0))))
    rw [positionSize_eq]
    omega
  · intro input
    change birdTableSize input.2.2.2.1 ≤
      encodedPositions input.1 + ((1 + natBits input.2.1) +
        (scheduleDet.accumulatorSize input.2.2.1 + (scheduleDet.accumulatorSize input.2.2.2.1 + (_ + 0))))
    rw [tableSize_eq, tableSize_eq]
    omega

private theorem pivotDetCapacity : SourceFold.Budget scheduleDet_fold scheduleDet
    (birdFoldInvariant scheduleDet) ⟨8,3⟩ :=
  birdFoldCapacity scheduleDet scheduleDet_fold pivotDetLayout

ptime_source_fold_bound scheduledPivotSearch using pivotDetCapacity

private def encodedPivots (pivots : List Pivot) : Nat :=
  (certifiedSchedule_graph.sourceFold.type5.value pivots).size

private def pivotSize (p : Pivot) : Nat := 3 + natBits p.1 + natBits p.2

private theorem encodedPivots_cons (p : Pivot) (rest : List Pivot) :
    encodedPivots (p :: rest) = 1 + pivotSize p + encodedPivots rest := by
  rcases p with ⟨i,j⟩
  change 1 + ((1 + ((1 + natBits i) + ((1 + natBits j) + 0))) + (encodedPivots rest + 0)) =
    1 + (3 + natBits i + natBits j) + encodedPivots rest
  omega

private theorem encodedPivots_length (pivots : List Pivot) : pivots.length ≤ encodedPivots pivots := by
  induction pivots with
  | nil => exact Nat.zero_le _
  | cons p rest ih =>
    rw [encodedPivots_cons, List.length_cons]
    omega

private theorem encodedPivots_member (pivots : List Pivot) (p : Pivot) (member : p ∈ pivots) :
    pivotSize p ≤ encodedPivots pivots := by
  induction pivots with
  | nil => cases member
  | cons q rest ih =>
    rw [encodedPivots_cons]
    rcases List.mem_cons.mp member with rfl | tail
    · omega
    · have smaller := ih tail
      omega

private theorem encodedPivots_le (pivots : List Pivot) (bound : Nat) (fits : ∀ p ∈ pivots, pivotSize p ≤ bound) :
    encodedPivots pivots ≤ 1 + pivots.length * (bound+1) := by
  induction pivots with
  | nil => change 1 ≤ _; simp
  | cons p rest ih =>
    rw [encodedPivots_cons, List.length_cons, Nat.add_mul, Nat.one_mul]
    have head := fits p List.mem_cons_self
    have tail := ih (fun q h => fits q (List.mem_cons_of_mem _ h))
    omega

private def encodedOption (x : Option Pivot) : Nat := (certifiedSchedule_graph.sourceFold.type10.value x).size

private def encodedTasks (xs : List (Option Pivot)) : Nat :=
  (certifiedSchedule_graph.sourceFold.type11.value xs).size

private theorem encodedOption_some (p : Pivot) : encodedOption (some p) = 1+pivotSize p := by
  rcases p with ⟨i,j⟩
  change 1 + ((1 + ((1 + natBits i) + ((1 + natBits j) + 0))) + 0) = 1 + (3 + natBits i + natBits j)
  omega

private theorem encodedTasks_cons (x : Option Pivot) (xs : List (Option Pivot)) :
    encodedTasks (x::xs) = 1 + encodedOption x + encodedTasks xs := by
  change 1 + (encodedOption x + (encodedTasks xs + 0)) = _
  omega

private theorem encodedTasks_member (xs : List (Option Pivot)) (p : Pivot)
    (present : some p ∈ xs) : pivotSize p ≤ encodedTasks xs := by
  induction xs with
  | nil => cases present
  | cons x xs ih =>
    rw [encodedTasks_cons]
    rcases List.mem_cons.mp present with eq | later
    · rw [← eq,encodedOption_some]
      omega
    · have bound := ih later
      omega

private def tasks (state : schedulePivot_state) : List (Option Pivot) := state.2.2.2
private def chosen (state : schedulePivot_state) : List Pivot := state.2.2.1.1.2
private def held (state : schedulePivot_state) : Option Pivot := state.2.2.1.2

private def supported (state : schedulePivot_state) (p : Pivot) : Prop :=
  p ∈ chosen state ∨ held state = some p ∨ some p ∈ tasks state

private def scheduleInvariant (input state : schedulePivot_state) : Prop :=
  (chosen state).length + (tasks state).length ≤ (chosen input).length + (tasks input).length ∧
  (∀ p ∈ chosen state, supported input p) ∧
  (∀ p, held state = some p → supported input p) ∧
  ∀ x ∈ tasks state, x ∈ tasks input

private theorem scanSize (acc : PivotScan) :
    schedulePivot.accumulatorSize acc = 3 + encodedPivots acc.1.2 + encodedOption acc.2 := by
  rcases acc with ⟨⟨flag,pivots⟩,choice⟩
  change 1 + ((1 + (1 + (encodedPivots pivots + 0))) + (encodedOption choice + 0)) =
    3+encodedPivots pivots+encodedOption choice
  omega

private theorem chosenSize_le (state : schedulePivot_state) : encodedPivots (chosen state) ≤ schedulePivot.inputSize state := by
  change _ ≤ (1+natBits state.1) + (_ + (schedulePivot.accumulatorSize state.2.2.1 + (_ + 0)))
  rw [scanSize]
  change encodedPivots (chosen state) ≤ _ + (_ + ((3+encodedPivots (chosen state)+_) + _))
  omega

private theorem optionSize_le (state : schedulePivot_state) : encodedOption (held state) ≤ schedulePivot.inputSize state := by
  change _ ≤ (1+natBits state.1) + (_ + (schedulePivot.accumulatorSize state.2.2.1 + (_ + 0)))
  rw [scanSize]
  change encodedOption (held state) ≤ _ + (_ + ((3+_+encodedOption (held state)) + _))
  omega

private theorem taskSize_le (state : schedulePivot_state) : encodedTasks (tasks state) ≤ schedulePivot.inputSize state := by
  change encodedTasks (tasks state) ≤ (1+natBits state.1) + (_ + (_ + (encodedTasks (tasks state) + 0)))
  omega

private theorem supported_small (state : schedulePivot_state) (p : Pivot) (available : supported state p) :
    pivotSize p ≤ schedulePivot.inputSize state := by
  rcases available with earlier | chosen | waiting
  · exact (encodedPivots_member _ _ earlier).trans (chosenSize_le _)
  · have h := optionSize_le state
    rw [chosen, encodedOption_some] at h
    omega
  · exact (encodedTasks_member _ _ waiting).trans (taskSize_le _)

private theorem schedulePreserves (input state : schedulePivot_state) (head : Option Pivot) (tail : List (Option Pivot))
    (good : scheduleInvariant input state) (remaining : schedulePivot.remaining state = head :: tail) :
    scheduleInvariant input (schedulePivot.advance state head tail) := by
  let acc := state.2.2.1
  let next := scanPivot state.1 state.2.1 acc head
  have original : (tasks state) = head :: tail := remaining
  obtain ⟨count,pivots,choice,available⟩ := good
  rw [original,List.length_cons] at count
  change next.1.2.length+tail.length ≤ _ ∧ (∀ p ∈ next.1.2, supported input p) ∧
    (∀ p, next.2 = some p → supported input p) ∧ (∀ x ∈ tail, x ∈ tasks input)
  have retain (x : Option Pivot) (present : x ∈ tail) : x ∈ tasks input := by
    apply available
    rw [original]
    exact List.mem_cons_of_mem _ present
  have knownHead : head ∈ tasks input := available head (by rw [original]; exact List.mem_cons_self ..)
  have unchanged (same : next = acc) : next.1.2.length+tail.length ≤
      (chosen input).length+(tasks input).length ∧ (∀ p ∈ next.1.2, supported input p) ∧
      (∀ p, next.2 = some p → supported input p) ∧ (∀ x ∈ tail, x ∈ tasks input) := by
    rw [same]
    change (chosen state).length+tail.length ≤ _ ∧ _ ∧ _ ∧ _
    exact ⟨by omega,pivots,choice,retain⟩
  have noChoice (p : Pivot) (invalid : none = some p) : supported input p := by cases invalid
  by_cases done : acc.1.1 = true
  · exact unchanged (by simp only [next,scanPivot,done,↓reduceIte])
  · cases head with
    | none =>
      cases heldValue : held state with
      | none =>
        have same : next = ((true,chosen state),none) := by
          have h : acc.2 = none := heldValue
          simp only [next,scanPivot,done,Bool.false_eq_true,↓reduceIte,h]
          rfl
        rw [same]
        change (chosen state).length+tail.length ≤ _ ∧ _ ∧ _ ∧ _
        exact ⟨by omega,pivots,noChoice,retain⟩
      | some pivot =>
        have same : next = ((false,chosen state ++ [pivot]),none) := by
          have h : acc.2 = some pivot := heldValue
          simp only [next,scanPivot,done,Bool.false_eq_true,↓reduceIte,h]
          rfl
        rw [same]
        simp only [List.length_append,List.length_singleton,List.mem_append,List.mem_singleton]
        exact ⟨by omega,fun p hx => hx.elim (pivots p) (fun eq => eq ▸ choice pivot heldValue),
          noChoice,retain⟩
    | some candidate =>
      by_cases has : acc.2.isSome = true
      · exact unchanged (by simp only [next,scanPivot,done,Bool.false_eq_true,↓reduceIte,has])
      · by_cases works : (pivotDeterminant state.1 state.2.1 (acc.1.2 ++ [candidate]) != 0) = true
        · have same : next = (acc.1,some candidate) := by simp only [next,scanPivot,done,Bool.false_eq_true,↓reduceIte,has,works]
          rw [same]
          change (chosen state).length+tail.length ≤ _ ∧ _ ∧ _ ∧ _
          exact ⟨by omega,pivots,fun p eq => (Option.some.inj eq) ▸ Or.inr (Or.inr knownHead),retain⟩
        · exact unchanged (by simp only [next,scanPivot,done,Bool.false_eq_true,↓reduceIte,has,works])

private theorem scheduleFits (input state : schedulePivot_state) (good : scheduleInvariant input state) :
    schedulePivot.accumulatorSize (schedulePivot.accumulator state) ≤ 8*(schedulePivot.inputSize input+1)^2 := by
  let N := schedulePivot.inputSize input
  have limited := good.1
  have initial : (chosen input).length ≤ N := (encodedPivots_length _).trans (chosenSize_le _)
  have fuel : (tasks input).length ≤ N := schedulePivot_remaining_length_le input
  have count : (chosen state).length ≤ 2*(N+1) := by omega
  have rows := encodedPivots_le (chosen state) N (fun p hp => supported_small input p (good.2.1 p hp))
  have entry : encodedOption (held state) ≤ N+1 := by
    cases doing : held state with
    | none => change 1 ≤ N+1; omega
    | some p =>
      rw [encodedOption_some]
      have maxSize : pivotSize p ≤ N := supported_small input p (good.2.2.1 p doing)
      omega
  have square := Nat.mul_le_mul_right (N+1) count
  rw [show 2*(N+1)*(N+1) = 2*(N+1)^2 by ring] at square
  have one : 1 ≤ (N+1)^2 := Nat.one_le_pow _ _ (Nat.succ_pos _)
  have lower : N+1 ≤ (N+1)^2 := by
    rw [pow_two]
    exact Nat.le_mul_of_pos_right _ (Nat.succ_pos _)
  change schedulePivot.accumulatorSize state.2.2.1 ≤ 8*(N+1)^2
  rw [scanSize]
  change 3+encodedPivots (chosen state)+encodedOption (held state) ≤ _
  omega

private theorem scheduleCapacity :
    SourceFold.Budget schedulePivot_fold schedulePivot scheduleInvariant ⟨8,2⟩ where
  initial _ := ⟨le_rfl,fun _ h => .inl h,fun _ h => .inr (.inl h),fun _ h => h⟩
  preserves := schedulePreserves
  fits := scheduleFits

ptime_source_fold_bound scheduledPivotSearch using scheduleCapacity
ptime_compile scheduledPivotSearch as certifiedSchedule

end TFNP.LinearSystem
