import TFNP.Reductions.StrongSpernerToPureCircuit.Feedback

/-!
# The purification circuit for StrongSperner

The first wires are the roots, one for each unary bit on each axis. Each
root has a disjoint block of fresh wires for a binary purification tree.
At each fork the left child supplies a copy and the right child continues
the tree. The last child supplies the final copy.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2, Step 1 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit

def forksPerRoot (x : StrongSperner.Instance) : Nat := copyCount x - 1

private def blockSize (x : StrongSperner.Instance) : Nat := 2 * forksPerRoot x

private def rootBlock (x : StrongSperner.Instance) (root : Nat) : Nat :=
  impurityBudget x + root * blockSize x

/-- First free wire after all purification blocks. -/
def purificationLimit (x : StrongSperner.Instance) : Nat := rootBlock x (impurityBudget x)

private def branchGates (root fresh : Nat) : List Unit → List Gate
  | [] => []
  | _ :: forks => .purify root fresh (fresh + 1) :: branchGates (fresh + 1) (fresh + 2) forks

def purificationGates (x : StrongSperner.Instance) : List Gate :=
  let forks := List.replicate (forksPerRoot x) ()
  (List.range (impurityBudget x)).flatMap fun root => branchGates root (rootBlock x root) forks

private def branchLeaves (root fresh : Nat) : List Unit → List Nat
  | [] => [root]
  | _ :: forks => fresh :: branchLeaves (fresh + 1) (fresh + 2) forks

private def branchLeaf (root fresh forks column : Nat) : Nat :=
  if forks == 0 then root
  else if column < forks then fresh + 2 * column else fresh + 2 * forks - 1

/-- The input wire for each copy of a root, in column order. -/
def rootLeafWires (x : StrongSperner.Instance) (root : Nat) : List Nat :=
  branchLeaves root (rootBlock x root) (List.replicate (forksPerRoot x) ())

/-- The wire for a copy of a root, computed directly from its indices. -/
def rootLeafWire (x : StrongSperner.Instance) (root column : Nat) : Nat :=
  branchLeaf root (rootBlock x root) (forksPerRoot x) column

private theorem branchLeaf_lookup (forks : List Unit) (root fresh column : Nat) (within : column < forks.length + 1) :
    (branchLeaves root fresh forks)[column]?.getD 0 = branchLeaf root fresh forks.length column := by
  induction forks generalizing root fresh column with
  | nil =>
    have only : column = 0 := by simp at within; omega
    subst column
    rfl
  | cons u rest ih =>
    cases column with
    | zero => simp [branchLeaves, branchLeaf]
    | succ column =>
      have earlier : column < rest.length + 1 := by simp only [List.length_cons] at within; omega
      change (branchLeaves (fresh + 1) (fresh + 2) rest)[column]?.getD 0 =
        branchLeaf root fresh (u :: rest).length (column + 1)
      rw [ih _ _ _ earlier]
      cases rest with
      | nil =>
        have only : column = 0 := by simp at earlier; omega
        subst column
        simp [branchLeaf]
      | cons v rest =>
        simp only [branchLeaf, List.length_cons, Nat.add_one_ne_zero, beq_iff_eq, ↓reduceIte,
          Nat.add_lt_add_iff_right]
        split <;> omega

private def branchTrace (assignment : List Value) (root fresh : Nat) : List Unit → PurificationTree
  | [] => .leaf (Gate.read assignment root)
  | _ :: forks =>
    .fork (Gate.read assignment root) (.leaf (Gate.read assignment fresh))
      (branchTrace assignment (fresh + 1) (fresh + 2) forks)

def traceRoot (x : StrongSperner.Instance) (assignment : List Value) (root : Nat) : PurificationTree :=
  branchTrace assignment root (rootBlock x root) (List.replicate (forksPerRoot x) ())

/-- Interpret the part of a submitted assignment belonging to one axis. -/
def axisRoots (x : StrongSperner.Instance) (assignment : List Value) (axis : Nat) :
    List PurificationTree :=
  (List.range (coordWidth x)).map fun i => traceRoot x assignment (coordWidth x * axis + i)

private theorem branch_leaf_reads (assignment : List Value) (root fresh : Nat) (forks : List Unit) :
    (branchTrace assignment root fresh forks).leaves =
      (branchLeaves root fresh forks).map (Gate.read assignment) := by
  induction forks generalizing root fresh with
  | nil => rfl
  | cons _ forks ih =>
    simp only [branchTrace, branchLeaves, PurificationTree.leaves, List.cons_append, List.nil_append,
      List.map_cons, ih]

theorem traceRoot_leaf_reads (x : StrongSperner.Instance) (assignment : List Value) (root : Nat) :
    (traceRoot x assignment root).leaves = (rootLeafWires x root).map (Gate.read assignment) :=
  branch_leaf_reads assignment root (rootBlock x root) (List.replicate (forksPerRoot x) ())

private theorem branch_outputs (root fresh : Nat) (forks : List Unit) :
    (branchGates root fresh forks).flatMap Gate.outputs = List.range' fresh (2 * forks.length) := by
  induction forks generalizing root fresh with
  | nil => rfl
  | cons u forks ih =>
    have count : 2 * (u :: forks).length = 2 * forks.length + 1 + 1 := by simp; omega
    simp only [branchGates, List.flatMap_cons, Gate.outputs, List.cons_append, List.nil_append,
      ih, count, List.range'_succ]

private theorem concat_ranges (base first count block : Nat) :
    ((List.range' first count).flatMap (fun j => List.range' (base + j * block) block)) =
      List.range' (base + first * block) (count * block) := by
  induction count generalizing first with
  | zero => simp
  | succ count ih =>
    have offset : base + (first + 1) * block = (base + first * block) + block := by
      rw [Nat.add_mul, Nat.one_mul, Nat.add_assoc]
    rw [List.range'_succ, List.flatMap_cons, ih, offset, List.range'_append_1]
    rw [Nat.succ_mul, Nat.add_comm block (count * block)]

theorem purificationGates_outputs (x : StrongSperner.Instance) :
    (purificationGates x).flatMap Gate.outputs =
      List.range' (impurityBudget x) (impurityBudget x * (2 * forksPerRoot x)) := by
  simp only [purificationGates, List.flatMap_assoc, branch_outputs, List.length_replicate,
    rootBlock, blockSize, List.range_eq_range']
  simpa only [Nat.zero_mul, Nat.add_zero] using
    concat_ranges (impurityBudget x) 0 (impurityBudget x) (2 * forksPerRoot x)

private theorem branch_wellFormed {root fresh cap : Nat} (forks : List Unit) (rootBound : root < fresh)
    (capBound : fresh + 2 * forks.length ≤ cap) :
    ∀ g ∈ branchGates root fresh forks, g.wellFormed cap = true := by
  induction forks generalizing root fresh with
  | nil => simp [branchGates]
  | cons _ forks ih =>
    simp only [List.length_cons] at capBound
    intro g h
    rcases List.mem_cons.mp h with rfl | tail
    · simp [Gate.wellFormed, Gate.inputs, Gate.outputs, (show root < cap by omega),
        (show fresh < cap by omega), (show fresh + 1 < cap by omega), rootBound.ne,
        (show root ≠ fresh + 1 by omega)]
    · exact ih (by omega) (by omega) g tail

theorem purificationGates_wellFormed (x : StrongSperner.Instance) :
    ∀ g ∈ purificationGates x, g.wellFormed (purificationLimit x) = true := by
  intro gate membership
  obtain ⟨root, rmem, member⟩ := List.mem_flatMap.mp membership
  have rootLt := List.mem_range.mp rmem
  have fresh : root < rootBlock x root := by unfold rootBlock; omega
  have scale := Nat.mul_le_mul_right (blockSize x) (Nat.succ_le_of_lt rootLt)
  have cap : rootBlock x root + 2 * (List.replicate (forksPerRoot x) ()).length ≤ purificationLimit x := by
    rw [List.length_replicate]
    change impurityBudget x + root * blockSize x + blockSize x ≤
      impurityBudget x + impurityBudget x * blockSize x
    rw [Nat.succ_mul] at scale
    omega
  exact branch_wellFormed _ fresh cap gate member

theorem purificationGates_base (x : StrongSperner.Instance) :
    ∀ g ∈ purificationGates x, g.baseGate = true := by
  intro g membership
  obtain ⟨root, _, occurs⟩ := List.mem_flatMap.mp membership
  suffices base : ∀ (forks : List Unit) (root fresh : Nat), g ∈ branchGates root fresh forks →
      g.baseGate = true from base _ root _ occurs
  intro forks root fresh h
  induction forks generalizing root fresh with
  | nil => simp [branchGates] at h
  | cons u rest ih =>
    rcases List.mem_cons.mp h with rfl | later
    · rfl
    · exact ih _ _ later

private theorem branch_values (assignment : List Value) (root fresh : Nat) (forks : List Unit) :
    (branchTrace assignment root fresh forks).value = Gate.read assignment root := by
  cases forks <;> rfl

private theorem branch_checked (assignment : List Value) (root fresh : Nat) (forks : List Unit)
    (accepted : ∀ g ∈ branchGates root fresh forks, g.accepts assignment = true) :
    (branchTrace assignment root fresh forks).checked = true := by
  induction forks generalizing root fresh with
  | nil => rfl
  | cons _ forks ih =>
    have head := accepted (.purify root fresh (fresh + 1)) (List.mem_cons_self ..)
    have tail := ih (fresh + 1) (fresh + 2) (fun g h => accepted g (List.mem_cons_of_mem _ h))
    change Gate.acceptsPurify (Gate.read assignment root) (Gate.read assignment fresh)
      (Gate.read assignment (fresh + 1)) = true at head
    change (Gate.acceptsPurify (Gate.read assignment root) (Gate.read assignment fresh)
      (branchTrace assignment (fresh + 1) (fresh + 2) forks).value && true &&
      (branchTrace assignment (fresh + 1) (fresh + 2) forks).checked) = true
    rw [branch_values, head, tail]
    rfl

private theorem branch_leaf_count (assignment : List Value) (root fresh : Nat) (forks : List Unit) :
    (branchTrace assignment root fresh forks).leaves.length = forks.length + 1 := by
  induction forks generalizing root fresh with
  | nil => rfl
  | cons _ forks ih =>
    simp only [branchTrace, PurificationTree.leaves, List.length_append, List.length_cons,
      List.length_nil, ih]
    omega

private theorem copies_pos (x : StrongSperner.Instance) (valid : x.valid = true) : 0 < copyCount x := by
  simp only [StrongSperner.Instance.valid, Bool.and_eq_true, decide_eq_true_eq] at valid
  have w : 0 < coordWidth x := by unfold coordWidth; omega
  have g : 0 < selectionGap x := by unfold selectionGap; omega
  have many := Nat.mul_pos w g
  unfold copyCount
  omega

theorem traceRoot_checked (x : StrongSperner.Instance) (assignment : List Value) (root : Nat)
    (rootBound : root < impurityBudget x)
    (accepted : ∀ g ∈ purificationGates x, g.accepts assignment = true) :
    (traceRoot x assignment root).checked = true :=
  branch_checked assignment root (rootBlock x root) _ (fun g hg =>
    accepted g (List.mem_flatMap.mpr ⟨root, List.mem_range.mpr rootBound, hg⟩))

theorem traceRoot_width (x : StrongSperner.Instance) (assignment : List Value) (root : Nat)
    (valid : x.valid = true) : (traceRoot x assignment root).leaves.length = copyCount x := by
  have pos := copies_pos x valid
  simp only [traceRoot, branch_leaf_count, List.length_replicate, forksPerRoot]
  omega

theorem rootLeafWires_width (x : StrongSperner.Instance) (root : Nat) (valid : x.valid = true) :
    (rootLeafWires x root).length = copyCount x := by
  have h := traceRoot_width x [] root valid
  rwa [traceRoot_leaf_reads, List.length_map] at h

theorem rootLeafWire_lookup (x : StrongSperner.Instance) (root column : Nat) (valid : x.valid = true)
    (within : column < copyCount x) : (rootLeafWires x root)[column]?.getD 0 = rootLeafWire x root column := by
  have pos := copies_pos x valid
  have fits : column < (List.replicate (forksPerRoot x) ()).length + 1 := by
    simp only [List.length_replicate, forksPerRoot]
    omega
  simpa only [rootLeafWires, rootLeafWire, List.length_replicate] using
    branchLeaf_lookup (List.replicate (forksPerRoot x) ()) root (rootBlock x root) column fits

theorem rootLeafWire_bound (x : StrongSperner.Instance) (root column : Nat) (h : root < impurityBudget x) :
    rootLeafWire x root column < purificationLimit x := by
  have scale := Nat.mul_le_mul_right (blockSize x) (Nat.succ_le_of_lt h)
  rw [Nat.succ_mul] at scale
  have stop : rootBlock x root + 2 * forksPerRoot x ≤ purificationLimit x := by
    change impurityBudget x + root * blockSize x + blockSize x ≤
      impurityBudget x + impurityBudget x * blockSize x
    omega
  have roots : impurityBudget x ≤ purificationLimit x := Nat.le_add_right ..
  simp only [rootLeafWire, branchLeaf, beq_iff_eq]
  split
  · exact h.trans_le roots
  · split <;> omega

theorem rootLeafWire_strict (x : StrongSperner.Instance) (column : Nat) :
    StrictMono (fun root => rootLeafWire x root column) := by
  intro a b h
  change rootLeafWire x a column < rootLeafWire x b column
  by_cases empty : forksPerRoot x = 0
  · simpa only [rootLeafWire, branchLeaf, beq_iff_eq, empty, ↓reduceIte] using h
  · have positive : 0 < blockSize x := by unfold blockSize; omega
    have before := Nat.mul_lt_mul_of_pos_right h positive
    simp only [rootLeafWire, branchLeaf, beq_iff_eq, empty, ↓reduceIte, rootBlock]
    split <;> omega

theorem axisRoots_length (x : StrongSperner.Instance) (assignment : List Value) (axis : Nat) :
    (axisRoots x assignment axis).length = coordWidth x := by
  simp only [axisRoots, List.length_map, List.length_range]

theorem axisRoots_checked (x : StrongSperner.Instance) (assignment : List Value) (axis : Nat)
    (axisBound : axis < x.axes.length) (valid : x.valid = true)
    (accepted : ∀ g ∈ purificationGates x, g.accepts assignment = true) :
    ∀ tree ∈ axisRoots x assignment axis, tree.leaves.length = copyCount x ∧ tree.checked = true := by
  intro tree ht
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp ht
  have localBound := List.mem_range.mp hi
  have scaled := Nat.mul_le_mul_left (coordWidth x) (Nat.succ_le_of_lt axisBound)
  rw [Nat.mul_succ, Nat.mul_comm (coordWidth x) x.axes.length] at scaled
  have bound : coordWidth x * axis + i < impurityBudget x := by unfold impurityBudget; omega
  exact ⟨traceRoot_width x assignment _ valid, traceRoot_checked x assignment _ bound accepted⟩

ptime_compile purificationGates

end TFNP.StrongSpernerToPureCircuit
