import TFNP.Data.Circuit.RationalTrace.Blocks

/-! # Sorting rational circuit wires with min and max -/

namespace TFNP.RationalCircuit

open PTime.Encoding

private def compareSize : Nat := 2

private def outputAt (start : Nat) : Nat := start
private def carryAt (start : Nat) : Nat := start + 1

private def compareGates (input head : Nat) : List Gate := [.max input head, .min input head]

structure SortBlock where
  gates : List Gate
  next : Nat
  pins : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

/-- Insert a wire into descending scores, sending the smaller score onward. -/
private def insertWire (fresh input : Nat) : List Nat → SortBlock
  | [] => ⟨[], fresh, [input]⟩
  | head :: tail =>
    let rest := insertWire (fresh + compareSize) (carryAt fresh) tail
    ⟨compareGates input head ++ rest.gates, rest.next, outputAt fresh :: rest.pins⟩

private def sortWires (fresh : Nat) : List Nat → SortBlock
  | [] => ⟨[], fresh, []⟩
  | head :: tail =>
    let prior := sortWires fresh tail
    let insert := insertWire prior.next head prior.pins
    ⟨prior.gates ++ insert.gates, insert.next, insert.pins⟩

private def insertValues (input : Rat) : List Rat → List Rat
  | [] => [input]
  | head :: tail => max input head :: insertValues (min input head) tail

private def sortValues : List Rat → List Rat
  | [] => []
  | head :: tail => insertValues head (sortValues tail)

private theorem insertValues_perm (input : Rat) (xs : List Rat) : (insertValues input xs).Perm (input :: xs) := by
  induction xs generalizing input with
  | nil => rfl
  | cons head tail ih =>
    refine ((ih (min input head)).cons (max input head)).trans ?_
    by_cases h : input ≤ head
    · rw [max_eq_right h, min_eq_left h]
      exact .swap ..
    · rw [max_eq_left (le_of_not_ge h), min_eq_right (le_of_not_ge h)]

private theorem insertValues_sorted (input : Rat) (xs : List Rat) (sorted : xs.Pairwise fun a b => b ≤ a) :
    (insertValues input xs).Pairwise fun a b => b ≤ a := by
  induction xs generalizing input with
  | nil => simp [insertValues]
  | cons head tail ih =>
    obtain ⟨dominates, rest⟩ := List.pairwise_cons.mp sorted
    apply List.pairwise_cons.mpr
    refine ⟨fun v hv => ?_, ih (min input head) rest⟩
    have occurrence := (insertValues_perm (min input head) tail).mem_iff.mp hv
    rcases List.mem_cons.mp occurrence with rfl | member
    · exact (min_le_left ..).trans (le_max_left ..)
    · exact (dominates v member).trans (le_max_right ..)

private theorem sortValues_perm (xs : List Rat) : (sortValues xs).Perm xs := by
  induction xs with
  | nil => rfl
  | cons head tail ih => exact (insertValues_perm head (sortValues tail)).trans (ih.cons head)

private theorem sortValues_sorted (xs : List Rat) : (sortValues xs).Pairwise fun a b => b ≤ a := by
  induction xs with
  | nil => exact .nil
  | cons head tail ih => exact insertValues_sorted head (sortValues tail) ih

@[simp] private theorem insertWire_next (fresh input : Nat) (xs : List Nat) :
    (insertWire fresh input xs).next = fresh + (insertWire fresh input xs).gates.length := by
  induction xs generalizing fresh input with
  | nil => simp [insertWire]
  | cons head tail ih =>
    simp only [insertWire, compareSize, carryAt, compareGates, List.length_append, List.length_cons, List.length_nil, ih (fresh + 2) (fresh + 1)]
    omega

@[simp] private theorem sortWires_next (fresh : Nat) (xs : List Nat) :
    (sortWires fresh xs).next = fresh + (sortWires fresh xs).gates.length := by
  induction xs generalizing fresh with
  | nil => simp [sortWires]
  | cons head tail ih => simp only [sortWires, insertWire_next, ih, List.length_append, Nat.add_assoc]

private theorem insertWire_width (fresh input : Nat) (pins : List Nat) :
    (insertWire fresh input pins).pins.length = pins.length + 1 ∧
      (insertWire fresh input pins).gates.length = 2 * pins.length := by
  induction pins generalizing fresh input with
  | nil => exact ⟨rfl, rfl⟩
  | cons head tail ih =>
    simp only [insertWire, compareSize, carryAt, compareGates, List.length_append, List.length_cons, List.length_nil, (ih (fresh + 2) (fresh + 1)).1,
      (ih (fresh + 2) (fresh + 1)).2, Nat.mul_succ, true_and]
    omega

@[simp] private theorem sortWires_pinCount (fresh : Nat) (pins : List Nat) :
    (sortWires fresh pins).pins.length = pins.length := by
  induction pins generalizing fresh with
  | nil => rfl
  | cons head tail ih =>
    change (insertWire (sortWires fresh tail).next head (sortWires fresh tail).pins).pins.length = _
    rw [(insertWire_width ..).1, ih, List.length_cons]

private theorem sortWires_gateCount (fresh : Nat) (pins : List Nat) :
    (sortWires fresh pins).gates.length = pins.length * (pins.length - 1) := by
  induction pins generalizing fresh with
  | nil => rfl
  | cons head tail ih =>
    change ((sortWires fresh tail).gates ++
      (insertWire (sortWires fresh tail).next head (sortWires fresh tail).pins).gates).length = _
    rw [List.length_append, (insertWire_width ..).2, sortWires_pinCount, ih, List.length_cons, Nat.add_sub_cancel]
    generalize tail.length = n
    cases n with
    | zero => rfl
    | succ n => simp only [Nat.add_sub_cancel]; ring

structure SortBlock.Wiring (ports fresh : Nat) (block : SortBlock) : Prop where
  valid : validGates ports fresh block.gates = true
  bound : ∀ i ∈ block.pins, i < block.next
  comparisons : ∀ g ∈ block.gates, ∃ a b, g = Gate.min a b ∨ g = Gate.max a b

private theorem insertWire_wiring (ports fresh input : Nat) (pins : List Nat)
    (inputReady : input < fresh) (pinsReady : ∀ i ∈ pins, i < fresh) :
    SortBlock.Wiring ports fresh (insertWire fresh input pins) := by
  induction pins generalizing fresh input with
  | nil =>
    refine ⟨rfl, ?_, ?_⟩
    · intro i hi
      obtain rfl := List.mem_singleton.mp hi
      exact inputReady
    · simp [insertWire]
  | cons head tail ih =>
    let rest := insertWire (fresh + 2) (fresh + 1) tail
    have headReady := pinsReady head (List.mem_cons_self ..)
    have later : SortBlock.Wiring ports (fresh + 2) rest := ih _ _ (by omega) (fun i hi =>
      (pinsReady i (List.mem_cons_of_mem _ hi)).trans_le (Nat.le_add_right ..))
    have highReady : (Gate.max input head).ready ports fresh = true := by
      simp only [Gate.ready, Bool.and_eq_true, decide_eq_true_eq, inputReady, headReady, and_self]
    have lowReady : (Gate.min input head).ready ports (fresh + 1) = true := by
      simp only [Gate.ready, Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by omega, by omega⟩
    refine ⟨?_, ?_, ?_⟩
    · change ((Gate.max input head).ready ports fresh && ((Gate.min input head).ready ports (fresh + 1) &&
        validGates ports (fresh + 2) rest.gates)) = true
      simp only [highReady, lowReady, later.valid, Bool.and_self]
    · intro i hi
      change i ∈ fresh :: rest.pins at hi
      rcases List.mem_cons.mp hi with eq | stays
      · subst i
        change fresh < rest.next
        rw [show rest.next = fresh + 2 + rest.gates.length from insertWire_next ..]
        omega
      · exact later.bound i stays
    · intro g hg
      change g ∈ Gate.max input head :: Gate.min input head :: rest.gates at hg
      rcases List.mem_cons.mp hg with rfl | member
      · exact ⟨input, head, Or.inr rfl⟩
      rcases List.mem_cons.mp member with rfl | member
      · exact ⟨input, head, Or.inl rfl⟩
      · exact later.comparisons g member

private theorem sortWires_wiring (ports fresh : Nat) (pins : List Nat) (pinsReady : ∀ i ∈ pins, i < fresh) :
    SortBlock.Wiring ports fresh (sortWires fresh pins) := by
  induction pins generalizing fresh with
  | nil => exact ⟨rfl, by simp [sortWires], by simp [sortWires]⟩
  | cons head tail ih =>
    let prior := sortWires fresh tail
    have first : SortBlock.Wiring ports fresh prior := ih fresh (fun i hi => pinsReady i (List.mem_cons_of_mem _ hi))
    have bound : fresh ≤ prior.next := by simp only [prior, sortWires_next, Nat.le_add_right]
    have later := insertWire_wiring ports prior.next head prior.pins
      ((pinsReady head (List.mem_cons_self ..)).trans_le bound) first.bound
    refine ⟨?_, later.bound, ?_⟩
    · change validGates ports fresh (prior.gates ++ (insertWire prior.next head prior.pins).gates) = true
      rw [validGates_append, ← show prior.next = fresh + prior.gates.length from sortWires_next ..]
      simp only [first.valid, later.valid, Bool.and_self]
    · intro g member
      rcases List.mem_append.mp member with before | after
      · exact first.comparisons g before
      · exact later.comparisons g after

private theorem insertWire_evaluated (ports values : Nat → Rat) (fresh input : Nat) (pins : List Nat)
    (h : Evaluated ports values fresh (insertWire fresh input pins).gates) :
    (insertWire fresh input pins).pins.map values = insertValues (values input) (pins.map values) := by
  induction pins generalizing fresh input with
  | nil => rfl
  | cons head tail ih =>
    change Evaluated ports values fresh ([.max input head, .min input head] ++ (insertWire (fresh + 2) (fresh + 1) tail).gates) at h
    have high : values fresh = max (values input) (values head) := h 0 (by simp)
    have low : values (fresh + 1) = min (values input) (values head) := h 1 (by simp)
    have suffix : Evaluated ports values (fresh + 2) (insertWire (fresh + 2) (fresh + 1) tail).gates := h.append.2
    simp only [insertWire, compareSize, carryAt, outputAt, List.map_cons, insertValues, ih _ _ suffix, high, low]

private theorem sortWires_evaluated (ports values : Nat → Rat) (fresh : Nat) (pins : List Nat)
    (h : Evaluated ports values fresh (sortWires fresh pins).gates) :
    (sortWires fresh pins).pins.map values = sortValues (pins.map values) := by
  induction pins generalizing fresh with
  | nil => rfl
  | cons head tail ih =>
    let prior := sortWires fresh tail
    change Evaluated ports values fresh (prior.gates ++ (insertWire prior.next head prior.pins).gates) at h
    have ⟨before, after⟩ := h.append
    have tailRead := ih fresh before
    have suffix : Evaluated ports values prior.next (insertWire prior.next head prior.pins).gates :=
      (sortWires_next fresh tail).symm ▸ after
    simp only [sortWires, List.map_cons, sortValues]
    rw [insertWire_evaluated ports values _ _ _ suffix, tailRead]

private theorem sortWires_correct (ports values : Nat → Rat) (fresh : Nat) (pins : List Nat)
    (h : Evaluated ports values fresh (sortWires fresh pins).gates) :
    let sorted := (sortWires fresh pins).pins.map values
    sorted.Perm (pins.map values) ∧ sorted.Pairwise fun a b => b ≤ a := by
  rw [sortWires_evaluated ports values fresh pins h]
  exact ⟨sortValues_perm _, sortValues_sorted _⟩

private def startRow (fresh row : Nat) : Nat := fresh + compareSize * (row * (row - 1) / 2)

private def pinAt (wires : List Nat) (i : Nat) : Nat := wires[i]?.getD 0

private def before (fresh : Nat) (reversePins : List Nat) (row i : Nat) : Nat :=
  if row == 1 then pinAt reversePins 0
  else
    let last := startRow fresh (row - 1)
    if i + 1 < row then outputAt (last + compareSize * i)
    else carryAt (last + compareSize * (row - 2))

private def cell (fresh : Nat) (reversePins : List Nat) (row i : Nat) : List Gate :=
  let offset := startRow fresh row
  let carried := if i == 0 then pinAt reversePins row else carryAt (offset + compareSize * (i - 1))
  compareGates carried (before fresh reversePins row i)

private def rowGates (fresh : Nat) (reversePins : List Nat) (row : Nat) : List Gate :=
  (List.range ((reversePins.take row).length)).flatMap (cell fresh reversePins row)

private def allGates (fresh : Nat) (reversePins : List Nat) : List Gate :=
  (List.range (reversePins.length - 1)).flatMap fun step => rowGates fresh reversePins (step + 1)

private def allPins (fresh : Nat) (reversePins : List Nat) : List Nat :=
  (List.range reversePins.length).map (before fresh reversePins reversePins.length)

/-- Build the insertion sorting network directly from its row and column indices.
The lengths controlling each loop come from the source list. -/
def sortNetwork (input : Nat × List Nat) : SortBlock :=
  let reversePins := input.2.reverse
  ⟨allGates input.1 reversePins, startRow input.1 reversePins.length, allPins input.1 reversePins⟩

private theorem startRow_succ (fresh n : Nat) :
    startRow fresh (n + 1) = startRow fresh n + compareSize * n := by
  cases n with
  | zero => simp [startRow]
  | succ n =>
    have numerator : (n + 1 + 1) * (n + 1) = (n + 1) * n + 2 * (n + 1) := by ring
    have half : (n + 1 + 1) * (n + 1) / 2 = (n + 1) * n / 2 + (n + 1) := by
      rw [numerator]
      omega
    simp only [startRow, Nat.add_sub_cancel]
    rw [half, Nat.mul_add, Nat.add_assoc]

private theorem insertWire_next_width (fresh a : Nat) (rest : List Nat) :
    (insertWire fresh a rest).next = fresh + compareSize * rest.length := by
  induction rest generalizing fresh a with
  | nil => simp [insertWire]
  | cons b rest ih =>
    simp only [insertWire, ih, List.length_cons, Nat.mul_succ]
    omega

private theorem insertWire_pinCount (fresh a : Nat) (rest : List Nat) :
    (insertWire fresh a rest).pins.length = rest.length + 1 := by
  induction rest generalizing fresh a with
  | nil => rfl
  | cons b rest ih => simp only [insertWire, List.length_cons, ih]

private theorem sortWires_rowEnd (fresh : Nat) (inputs : List Nat) :
    (sortWires fresh inputs).next = startRow fresh inputs.length := by
  induction inputs with
  | nil => simp [sortWires, startRow]
  | cons a rest ih =>
    simp only [sortWires, List.length_cons, insertWire_next_width, sortWires_pinCount, startRow_succ, ih]

private theorem insertWire_pinAt (fresh a : Nat) (rest : List Nat) (i : Nat) (hi : i ≤ rest.length) :
    pinAt (insertWire fresh a rest).pins i =
      if i < rest.length then outputAt (fresh + compareSize * i)
      else if rest.isEmpty then a else carryAt (fresh + compareSize * (rest.length - 1)) := by
  induction rest generalizing fresh a i with
  | nil =>
    have zero : i = 0 := by simpa using hi
    subst i
    rfl
  | cons b rest ih =>
    cases i with
    | zero => simp [insertWire, pinAt]
    | succ i =>
      have next : i ≤ rest.length := by simpa using hi
      change pinAt (insertWire (fresh + compareSize) (carryAt fresh) rest).pins i = _
      rw [ih _ _ i next]
      simp only [List.length_cons, Nat.succ_lt_succ_iff, List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte,
        Nat.add_sub_cancel]
      by_cases inner : i < rest.length
      · simp only [inner, ↓reduceIte, Nat.mul_succ]
        congr 1
        omega
      · simp only [inner, ↓reduceIte]
        cases rest with
        | nil => simp
        | cons c cs =>
          simp only [List.isEmpty_cons, Bool.false_eq_true, ↓reduceIte, List.length_cons, Nat.add_sub_cancel,
            Nat.mul_succ]
          congr 1
          omega

private def indexedInsert (fresh a : Nat) (rest : List Nat) (i : Nat) : List Gate :=
  compareGates (if i == 0 then a else carryAt (fresh + compareSize * (i - 1)))
    (pinAt rest i)

private theorem indexedInsert_succ (fresh a b : Nat) (rest : List Nat) (i : Nat) :
    indexedInsert (fresh + compareSize) (carryAt fresh) rest i = indexedInsert fresh a (b :: rest) (i + 1) := by
  have prior : i ≠ 0 → fresh + compareSize + compareSize * (i - 1) = fresh + compareSize * i := by
    intro pos
    have times := congrArg (compareSize * ·) (show i - 1 + 1 = i by omega)
    rw [Nat.mul_succ] at times
    omega
  simp only [indexedInsert, pinAt, List.getElem?_cons_succ, Nat.add_sub_cancel, Nat.succ_ne_zero,
    beq_iff_eq, ↓reduceIte]
  by_cases zero : i = 0
  · subst i
    simp
  · simp [zero, prior zero]

private theorem insertWire_gateList (fresh a : Nat) (rest : List Nat) :
    (insertWire fresh a rest).gates = (List.range rest.length).flatMap (indexedInsert fresh a rest) := by
  induction rest generalizing fresh a with
  | nil => rfl
  | cons b rest ih =>
    simp only [insertWire, List.length_cons, List.range_succ_eq_map, List.flatMap_cons, List.flatMap_map, ih]
    congr 1
    apply List.flatMap_congr
    intro i _
    exact indexedInsert_succ fresh a b rest i

private theorem sortWires_pinAt (fresh : Nat) (inputs : List Nat) {i : Nat} (hi : i < inputs.length) :
    pinAt (sortWires fresh inputs).pins i = before fresh inputs.reverse inputs.length i := by
  cases inputs with
  | nil => simp at hi
  | cons a rest =>
    cases rest with
    | nil =>
      have z : i = 0 := by simp at hi; omega
      subst i
      rfl
    | cons b rest =>
      let tail := b :: rest
      have il : i ≤ (sortWires fresh tail).pins.length := by
        rw [sortWires_pinCount]
        simpa only [tail, List.length_cons, Nat.lt_succ_iff] using hi
      change pinAt (insertWire (sortWires fresh tail).next a (sortWires fresh tail).pins).pins i = _
      rw [insertWire_pinAt _ _ _ _ il, sortWires_rowEnd, sortWires_pinCount]
      have nonempty : (sortWires fresh tail).pins.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, sortWires_pinCount]
        simp [tail]
      simp only [before, List.length_cons, beq_iff_eq, Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Nat.add_lt_add_iff_right, nonempty, Bool.false_eq_true, tail,
        show rest.length + 1 + 1 - 2 = rest.length by omega]

private theorem sortWires_allPins (fresh : Nat) (inputs : List Nat) :
    (sortWires fresh inputs).pins = allPins fresh inputs.reverse := by
  apply List.ext_getElem
  · simp [allPins, sortWires_pinCount]
  · intro i hi hj
    have inside : i < inputs.length := sortWires_pinCount fresh inputs ▸ hi
    have pin := sortWires_pinAt fresh inputs inside
    simpa only [pinAt, List.getElem?_eq_getElem hi, Option.getD_some, allPins, List.getElem_map,
      List.getElem_range, List.length_reverse] using pin

private theorem pinAt_append_left (left right : List Nat) {i : Nat} (hi : i < left.length) :
    pinAt (left ++ right) i = pinAt left i := by
  simp only [pinAt, List.getElem?_append_left hi]

private theorem before_append (fresh : Nat) (left right : List Nat) (row i : Nat) (within : row ≤ left.length) :
    before fresh (left ++ right) row i = before fresh left row i := by
  unfold before
  split
  · rename_i one
    have rowOne := beq_iff_eq.mp one
    exact pinAt_append_left left right (by omega)
  · rfl

private theorem row_append (fresh : Nat) (left right : List Nat) (row : Nat) (within : row < left.length) :
    rowGates fresh (left ++ right) row = rowGates fresh left row := by
  have limit := within.le.trans (Nat.le_add_right left.length right.length)
  simp only [rowGates, List.length_take, List.length_append, min_eq_left within.le, min_eq_left limit]
  apply List.flatMap_congr
  intro i _
  simp only [cell, before_append fresh left right row _ within.le, pinAt_append_left left right within]

private theorem lastRow (fresh a : Nat) (rest : List Nat) :
    rowGates fresh (a :: rest).reverse rest.length =
      (insertWire (sortWires fresh rest).next a (sortWires fresh rest).pins).gates := by
  rw [insertWire_gateList, sortWires_rowEnd, sortWires_pinCount]
  simp only [rowGates, List.reverse_cons, List.length_take, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil, Nat.zero_add, min_eq_left (Nat.le_succ rest.length)]
  apply List.flatMap_congr
  intro i hi
  have index := List.mem_range.mp hi
  have prior := sortWires_pinAt fresh rest index
  have last : pinAt (rest.reverse ++ [a]) rest.length = a := by
    unfold pinAt
    rw [List.getElem?_append_right (by simp)]
    simp
  simp only [cell, indexedInsert, before_append fresh rest.reverse [a] rest.length i (by simp), prior, last]

private theorem sortWires_allGates (fresh : Nat) (inputs : List Nat) :
    (sortWires fresh inputs).gates = allGates fresh inputs.reverse := by
  induction inputs with
  | nil => rfl
  | cons a rest ih =>
    by_cases empty : rest = []
    · subst rest
      rfl
    have count : 0 < rest.length := List.length_pos_iff.mpr empty
    have sizes : (a :: rest).reverse.length - 1 = (rest.length - 1) + 1 := by simp; omega
    have earlier : ((List.range (rest.length - 1)).flatMap (fun step =>
        rowGates fresh (rest.reverse ++ [a]) (step + 1))) = allGates fresh rest.reverse := by
      simp only [allGates, List.length_reverse]
      apply List.flatMap_congr
      intro step hs
      have limit := List.mem_range.mp hs
      apply row_append
      simpa only [List.length_reverse] using (show step + 1 < rest.length by omega)
    change ((sortWires fresh rest).gates ++ (insertWire (sortWires fresh rest).next a
      (sortWires fresh rest).pins).gates) = ((List.range ((a :: rest).reverse.length - 1)).flatMap
        (fun step => rowGates fresh (a :: rest).reverse (step + 1)))
    rw [ih, sizes, List.range_succ, List.flatMap_append]
    simp only [List.reverse_cons, earlier, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show rest.length - 1 + 1 = rest.length by omega]
    simpa only [List.reverse_cons] using congrArg (allGates fresh rest.reverse ++ ·) (lastRow fresh a rest).symm

private theorem sortNetwork_eq_sortWires (fresh : Nat) (inputs : List Nat) :
    sortNetwork (fresh, inputs) = sortWires fresh inputs := by
  cases h : sortWires fresh inputs with
  | mk gates next pins =>
    have size := sortWires_rowEnd fresh inputs
    have sorted := sortWires_allGates fresh inputs
    have exit := sortWires_allPins fresh inputs
    rw [h] at size sorted exit
    simp only [sortNetwork, List.length_reverse]
    rw [← size, ← sorted, ← exit]

theorem sortNetwork_next (fresh : Nat) (pins : List Nat) :
    (sortNetwork (fresh, pins)).next = fresh + (sortNetwork (fresh, pins)).gates.length := by
  rw [sortNetwork_eq_sortWires, sortWires_next]

theorem sortNetwork_pinCount (fresh : Nat) (pins : List Nat) :
    (sortNetwork (fresh, pins)).pins.length = pins.length := by
  rw [sortNetwork_eq_sortWires, sortWires_pinCount]

theorem sortNetwork_gateCount (fresh : Nat) (pins : List Nat) :
    (sortNetwork (fresh, pins)).gates.length = pins.length * (pins.length - 1) := by
  rw [sortNetwork_eq_sortWires, sortWires_gateCount]

theorem sortNetwork_wiring (ports fresh : Nat) (pins : List Nat) (pinsReady : ∀ i ∈ pins, i < fresh) :
    SortBlock.Wiring ports fresh (sortNetwork (fresh, pins)) := by
  rw [sortNetwork_eq_sortWires]
  exact sortWires_wiring ports fresh pins pinsReady

theorem sortNetwork_correct (ports values : Nat → Rat) (fresh : Nat) (pins : List Nat)
    (h : Evaluated ports values fresh (sortNetwork (fresh, pins)).gates) :
    let sorted := (sortNetwork (fresh, pins)).pins.map values
    sorted.Perm (pins.map values) ∧ sorted.Pairwise fun a b => b ≤ a := by
  rw [sortNetwork_eq_sortWires] at h ⊢
  exact sortWires_correct ports values fresh pins h

ptime_compile sortNetwork

end TFNP.RationalCircuit
