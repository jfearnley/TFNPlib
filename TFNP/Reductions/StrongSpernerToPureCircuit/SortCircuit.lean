import TFNP.Reductions.StrongSpernerToPureCircuit.NorGadgets

/-!
# The weak sorting circuit

Insert each wire into the already constructed suffix network. Each
comparator allocates its own consecutive block of wires. The construction
returns the first free wire along with the gate list and the sorted pins.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2, Step 3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

open PTime.Encoding

structure SortBlock where
  next : Nat
  gates : List Gate
  pins : List Nat
  deriving Repr, DecidableEq, BinaryEncoding

private def insertWire (fresh wire : Nat) : List Nat → SortBlock
  | [] => ⟨fresh, [], [wire]⟩
  | b :: rest =>
    let tail := insertWire (fresh + compareSize) (compareHigh fresh) rest
    ⟨tail.next, compareGates wire b fresh ++ tail.gates, compareLow fresh :: tail.pins⟩

private def sortBlock (fresh : Nat) : List Nat → SortBlock
  | [] => ⟨fresh, [], []⟩
  | a :: rest =>
    let suffix := sortBlock fresh rest
    let inserted := insertWire suffix.next a suffix.pins
    ⟨inserted.next, suffix.gates ++ inserted.gates, inserted.pins⟩

private def startRow (fresh row : Nat) : Nat := fresh + compareSize * (row * (row - 1) / 2)

private def pinAt (wires : List Nat) (i : Nat) : Nat := wires[i]?.getD 0

private def before (fresh : Nat) (reversePins : List Nat) (row i : Nat) : Nat :=
  if row == 1 then pinAt reversePins 0
  else
    let last := startRow fresh (row - 1)
    if i + 1 < row then compareLow (last + compareSize * i)
    else compareHigh (last + compareSize * (row - 2))

private def cell (fresh : Nat) (reversePins : List Nat) (row i : Nat) : List Gate :=
  let offset := startRow fresh row
  let carried := if i == 0 then pinAt reversePins row else compareHigh (offset + compareSize * (i - 1))
  compareGates carried (before fresh reversePins row i) (offset + compareSize * i)

private def rowGates (fresh : Nat) (reversePins : List Nat) (row : Nat) : List Gate :=
  (List.range ((reversePins.take row).length)).flatMap (cell fresh reversePins row)

private def allGates (fresh : Nat) (reversePins : List Nat) : List Gate :=
  (List.range (reversePins.length - 1)).flatMap fun step => rowGates fresh reversePins (step + 1)

private def allPins (fresh : Nat) (reversePins : List Nat) : List Nat :=
  (List.range reversePins.length).map (before fresh reversePins reversePins.length)

/-- Build the insertion sorting network directly from its row and column indices.
The lengths controlling each loop come from the source list. -/
def sortWires (input : Nat × List Nat) : SortBlock :=
  let reversePins := input.2.reverse
  ⟨startRow input.1 reversePins.length, allGates input.1 reversePins, allPins input.1 reversePins⟩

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

private theorem insertWire_next (fresh a : Nat) (rest : List Nat) :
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

private theorem sortBlock_pinCount (fresh : Nat) (inputs : List Nat) :
    (sortBlock fresh inputs).pins.length = inputs.length := by
  induction inputs with
  | nil => rfl
  | cons a rest ih => simp only [sortBlock, insertWire_pinCount, List.length_cons, ih]

private theorem sortBlock_next (fresh : Nat) (inputs : List Nat) :
    (sortBlock fresh inputs).next = startRow fresh inputs.length := by
  induction inputs with
  | nil => simp [sortBlock, startRow]
  | cons a rest ih =>
    simp only [sortBlock, List.length_cons, insertWire_next, sortBlock_pinCount, startRow_succ, ih]

private theorem insertWire_pinAt (fresh a : Nat) (rest : List Nat) (i : Nat) (hi : i ≤ rest.length) :
    pinAt (insertWire fresh a rest).pins i =
      if i < rest.length then compareLow (fresh + compareSize * i)
      else if rest.isEmpty then a else compareHigh (fresh + compareSize * (rest.length - 1)) := by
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
      change pinAt (insertWire (fresh + compareSize) (compareHigh fresh) rest).pins i = _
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
  compareGates (if i == 0 then a else compareHigh (fresh + compareSize * (i - 1)))
    (pinAt rest i) (fresh + compareSize * i)

private theorem indexedInsert_succ (fresh a b : Nat) (rest : List Nat) (i : Nat) :
    indexedInsert (fresh + compareSize) (compareHigh fresh) rest i = indexedInsert fresh a (b :: rest) (i + 1) := by
  have place : fresh + compareSize + compareSize * i = fresh + compareSize * (i + 1) := by
    rw [Nat.mul_succ]
    omega
  have prior : i ≠ 0 → fresh + compareSize + compareSize * (i - 1) = fresh + compareSize * i := by
    intro pos
    have times := congrArg (compareSize * ·) (show i - 1 + 1 = i by omega)
    rw [Nat.mul_succ] at times
    omega
  simp only [indexedInsert, pinAt, List.getElem?_cons_succ, place, Nat.add_sub_cancel, Nat.succ_ne_zero,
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

private theorem sortBlock_pinAt (fresh : Nat) (inputs : List Nat) {i : Nat} (hi : i < inputs.length) :
    pinAt (sortBlock fresh inputs).pins i = before fresh inputs.reverse inputs.length i := by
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
      have il : i ≤ (sortBlock fresh tail).pins.length := by
        rw [sortBlock_pinCount]
        simpa only [tail, List.length_cons, Nat.lt_succ_iff] using hi
      change pinAt (insertWire (sortBlock fresh tail).next a (sortBlock fresh tail).pins).pins i = _
      rw [insertWire_pinAt _ _ _ _ il, sortBlock_next, sortBlock_pinCount]
      have nonempty : (sortBlock fresh tail).pins.isEmpty = false := by
        rw [List.isEmpty_eq_false_iff, ← List.length_pos_iff, sortBlock_pinCount]
        simp [tail]
      simp only [before, List.length_cons, beq_iff_eq, Nat.succ.injEq, Nat.succ_ne_zero, ↓reduceIte,
        Nat.add_sub_cancel, Nat.add_lt_add_iff_right, nonempty, Bool.false_eq_true, tail,
        show rest.length + 1 + 1 - 2 = rest.length by omega]

private theorem sortBlock_allPins (fresh : Nat) (inputs : List Nat) :
    (sortBlock fresh inputs).pins = allPins fresh inputs.reverse := by
  apply List.ext_getElem
  · simp [allPins, sortBlock_pinCount]
  · intro i hi hj
    have inside : i < inputs.length := sortBlock_pinCount fresh inputs ▸ hi
    have pin := sortBlock_pinAt fresh inputs inside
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
      (insertWire (sortBlock fresh rest).next a (sortBlock fresh rest).pins).gates := by
  rw [insertWire_gateList, sortBlock_next, sortBlock_pinCount]
  simp only [rowGates, List.reverse_cons, List.length_take, List.length_append, List.length_reverse,
    List.length_cons, List.length_nil, Nat.zero_add, min_eq_left (Nat.le_succ rest.length)]
  apply List.flatMap_congr
  intro i hi
  have index := List.mem_range.mp hi
  have prior := sortBlock_pinAt fresh rest index
  have last : pinAt (rest.reverse ++ [a]) rest.length = a := by
    unfold pinAt
    rw [List.getElem?_append_right (by simp)]
    simp
  simp only [cell, indexedInsert, before_append fresh rest.reverse [a] rest.length i (by simp), prior, last]

private theorem sortBlock_allGates (fresh : Nat) (inputs : List Nat) :
    (sortBlock fresh inputs).gates = allGates fresh inputs.reverse := by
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
    change ((sortBlock fresh rest).gates ++ (insertWire (sortBlock fresh rest).next a
      (sortBlock fresh rest).pins).gates) = ((List.range ((a :: rest).reverse.length - 1)).flatMap
        (fun step => rowGates fresh (a :: rest).reverse (step + 1)))
    rw [ih, sizes, List.range_succ, List.flatMap_append]
    simp only [List.reverse_cons, earlier, List.flatMap_cons, List.flatMap_nil, List.append_nil]
    rw [show rest.length - 1 + 1 = rest.length by omega]
    simpa only [List.reverse_cons] using congrArg (allGates fresh rest.reverse ++ ·) (lastRow fresh a rest).symm

private theorem sortWires_eq_sortBlock (fresh : Nat) (inputs : List Nat) :
    sortWires (fresh, inputs) = sortBlock fresh inputs := by
  cases h : sortBlock fresh inputs with
  | mk next gates pins =>
    have size := sortBlock_next fresh inputs
    have sorted := sortBlock_allGates fresh inputs
    have exit := sortBlock_allPins fresh inputs
    rw [h] at size sorted exit
    simp only [sortWires, List.length_reverse]
    rw [← size, ← sorted, ← exit]

structure SortBlock.Wiring (fresh : Nat) (inputs : List Nat) (block : SortBlock) : Prop where
  advances : fresh ≤ block.next
  outputs : block.gates.flatMap Gate.outputs = List.range' fresh (block.next - fresh)
  basis : ∀ g ∈ block.gates, g.baseGate = true
  valid : ∀ g ∈ block.gates, g.wellFormed block.next = true
  pinCount : block.pins.length = inputs.length
  pinReady : ∀ i ∈ block.pins, i < block.next
  pinUnique : block.pins.Nodup
  originalPin : ∀ i ∈ block.pins, i < fresh → i ∈ inputs

open SortBlock (Wiring)

private theorem wellFormed_extend {g : Gate} {lo hi : Nat} (valid : g.wellFormed lo = true) (le : lo ≤ hi) :
    g.wellFormed hi = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  exact ⟨fun i hi => (valid.1 i hi).trans_le le, valid.2⟩

private theorem adjacent_ranges {fresh middle next : Nat} (left : fresh ≤ middle) (right : middle ≤ next) :
    List.range' fresh (middle - fresh) ++ List.range' middle (next - middle) =
      List.range' fresh (next - fresh) := by
  have start : fresh + (middle - fresh) = middle := by omega
  have total : (middle - fresh) + (next - middle) = next - fresh := by omega
  simpa only [start, total] using
    (List.range'_append_1 (s := fresh) (m := middle - fresh) (n := next - middle))

private theorem insertWire_wiring (fresh wire : Nat) (rest : List Nat)
    (ready : ∀ i ∈ wire :: rest, i < fresh) (unique : (wire :: rest).Nodup) :
    Wiring fresh (wire :: rest) (insertWire fresh wire rest) := by
  induction rest generalizing fresh wire with
  | nil =>
    refine ⟨Nat.le_refl _, by simp [insertWire], by simp [insertWire], by simp [insertWire], rfl,
      ready, unique, fun _ h _ => h⟩
  | cons b rest ih =>
    have oldTail := (List.nodup_cons.mp unique).2
    have freshLow : compareLow fresh < fresh + compareSize := by simp [compareLow, compareSize]
    have old (i : Nat) (hi : i ∈ rest) : i < fresh :=
      ready i (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hi))
    have nextReady : ∀ i ∈ compareHigh fresh :: rest, i < fresh + compareSize := by
      intro i hi
      rcases List.mem_cons.mp hi with rfl | ho
      · simp [compareHigh, compareSize]
      · exact (old i ho).trans_le (Nat.le_add_right _ _)
    have nextUnique : (compareHigh fresh :: rest).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, (List.nodup_cons.mp oldTail).2⟩
      intro h
      have less := old _ h
      unfold compareHigh at less
      omega
    let tail := insertWire (fresh + compareSize) (compareHigh fresh) rest
    have good : Wiring (fresh + compareSize) (compareHigh fresh :: rest) tail :=
      ih (fresh + compareSize) (compareHigh fresh) nextReady nextUnique
    change Wiring fresh (wire :: b :: rest)
      ⟨tail.next, compareGates wire b fresh ++ tail.gates, compareLow fresh :: tail.pins⟩
    refine ⟨(Nat.le_add_right _ _).trans good.advances, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · simp only [List.flatMap_append, compareGates_outputs, good.outputs]
      simpa only [Nat.add_sub_cancel_left] using adjacent_ranges (Nat.le_add_right fresh compareSize) good.advances
    · intro g hg
      exact (List.mem_append.mp hg).elim (compareGates_base wire b fresh g) (good.basis g)
    · intro g hg
      rcases List.mem_append.mp hg with cmp | later
      · exact compareGates_wellFormed (ready wire (List.mem_cons_self ..))
          (ready b (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
          (fun eq => (List.nodup_cons.mp unique).1 (by simp [eq])) good.advances g cmp
      · exact good.valid g later
    · simp only [List.length_cons, good.pinCount]
    · intro i hi
      rcases List.mem_cons.mp hi with rfl | later
      · exact freshLow.trans_le good.advances
      · exact good.pinReady i later
    · refine List.nodup_cons.mpr ⟨?_, good.pinUnique⟩
      intro clash
      rcases List.mem_cons.mp (good.originalPin _ clash freshLow) with eq | earlier
      · simp [compareLow, compareHigh] at eq
      · have less := old _ earlier
        unfold compareLow at less
        omega
    · intro i hi lo
      rcases List.mem_cons.mp hi with rfl | later
      · unfold compareLow at lo
        omega
      · rcases List.mem_cons.mp (good.originalPin i later (lo.trans_le (Nat.le_add_right _ _))) with eq | fromTail
        · rw [eq] at lo
          unfold compareHigh at lo
          omega
        · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ fromTail)

private theorem sortBlock_wiring (fresh : Nat) (inputs : List Nat)
    (ready : ∀ i ∈ inputs, i < fresh) (unique : inputs.Nodup) :
    Wiring fresh inputs (sortBlock fresh inputs) := by
  induction inputs with
  | nil => exact ⟨Nat.le_refl _, by simp [sortBlock], by simp [sortBlock], by simp [sortBlock], rfl,
      by simp [sortBlock], List.nodup_nil, by simp [sortBlock]⟩
  | cons a rest ih =>
    let suffix := sortBlock fresh rest
    have good : Wiring fresh rest suffix :=
      ih (fun i hi => ready i (List.mem_cons_of_mem _ hi)) (List.nodup_cons.mp unique).2
    have old := ready a (List.mem_cons_self ..)
    have inputReady : ∀ i ∈ a :: suffix.pins, i < suffix.next := by
      intro i hi
      exact (List.mem_cons.mp hi).elim (fun eq => eq.symm ▸ old.trans_le good.advances) (good.pinReady i)
    have inputUnique : (a :: suffix.pins).Nodup := by
      refine List.nodup_cons.mpr ⟨?_, good.pinUnique⟩
      intro h
      exact (List.nodup_cons.mp unique).1 (good.originalPin _ h old)
    let inserted := insertWire suffix.next a suffix.pins
    have new : Wiring suffix.next (a :: suffix.pins) inserted :=
      insertWire_wiring suffix.next a suffix.pins inputReady inputUnique
    change Wiring fresh (a :: rest) ⟨inserted.next, suffix.gates ++ inserted.gates, inserted.pins⟩
    refine ⟨good.advances.trans new.advances, ?_, ?_, ?_, ?_, new.pinReady, new.pinUnique, ?_⟩
    · simp only [List.flatMap_append, good.outputs, new.outputs]
      exact adjacent_ranges good.advances new.advances
    · intro g hg
      exact (List.mem_append.mp hg).elim (good.basis g) (new.basis g)
    · intro g hg
      exact (List.mem_append.mp hg).elim (fun first => wellFormed_extend (good.valid g first) new.advances)
        (new.valid g)
    · simp only [new.pinCount, List.length_cons, good.pinCount]
    · intro i hi h
      rcases List.mem_cons.mp (new.originalPin i hi (h.trans_le good.advances)) with eq | cameFrom
      · exact List.mem_cons.mpr (Or.inl eq)
      · exact List.mem_cons_of_mem _ (good.originalPin i cameFrom h)

theorem sortWires_wiring (fresh : Nat) (inputs : List Nat)
    (ready : ∀ i ∈ inputs, i < fresh) (unique : inputs.Nodup) :
    Wiring fresh inputs (sortWires (fresh, inputs)) := by
  rw [sortWires_eq_sortBlock]
  exact sortBlock_wiring fresh inputs ready unique

private theorem insertWire_checked (assignment : List Value) (fresh a : Nat) (rest : List Nat)
    (accepted : ∀ g ∈ (insertWire fresh a rest).gates, g.accepts assignment = true) :
    InsertCheck (Gate.read assignment a) (rest.map (Gate.read assignment))
      ((insertWire fresh a rest).pins.map (Gate.read assignment)) := by
  induction rest generalizing fresh a with
  | nil => exact .nil _
  | cons b rest ih =>
    have pair := compareGates_correct assignment a b fresh (fun g hg => accepted g (List.mem_append_left _ hg))
    have tail := ih (fresh + compareSize) (compareHigh fresh)
      (fun g hg => accepted g (List.mem_append_right _ hg))
    exact .cons pair.1 pair.2 tail

theorem sortWires_checked (assignment : List Value) (fresh : Nat) (inputs : List Nat)
    (accepted : ∀ g ∈ (sortWires (fresh, inputs)).gates, g.accepts assignment = true) :
    SortCheck (inputs.map (Gate.read assignment)) ((sortWires (fresh, inputs)).pins.map (Gate.read assignment)) := by
  rw [sortWires_eq_sortBlock] at accepted ⊢
  induction inputs with
  | nil => exact .nil
  | cons a rest ih =>
    let suffix := sortBlock fresh rest
    have tail := ih (fun g hg => accepted g (List.mem_append_left _ hg))
    have step := insertWire_checked assignment suffix.next a suffix.pins
      (fun g hg => accepted g (List.mem_append_right _ hg))
    exact .cons tail step

ptime_compile sortWires

end TFNP.PureCircuit
