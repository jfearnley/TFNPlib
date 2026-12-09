import TFNP.Reductions.StrongSpernerToPureCircuit.Sorting

/-!
# NOT, COPY, and comparators in the PureCircuit basis

PURIFY supplies two distinct wires for a NOR with equal pure inputs.
Two such NOT blocks copy a pure bit, and De Morgan's laws give the robust
AND and OR outputs of a comparator.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Corollary 2.2 and §3.2,
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

def notGates (input fresh output : Nat) : List Gate :=
  [.purify input fresh (fresh + 1), .nor fresh (fresh + 1) output]

theorem notGates_outputs (input fresh output : Nat) :
    (notGates input fresh output).flatMap Gate.outputs = [fresh, fresh + 1, output] := rfl

theorem notGates_wellFormed {input fresh output cap : Nat} (ready : input < fresh)
    (room : fresh + 1 < cap) (result : output < cap)
    (disjoint : output ≠ fresh ∧ output ≠ fresh + 1) :
    ∀ g ∈ notGates input fresh output, g.wellFormed cap = true := by
  intro g hg
  rcases (show g = .purify input fresh (fresh + 1) ∨ g = .nor fresh (fresh + 1) output by
    simpa [notGates] using hg) with rfl | rfl
  · simp [Gate.wellFormed, Gate.inputs, Gate.outputs, (show input < cap by omega),
      (show fresh < cap by omega), room, ready.ne, (show input ≠ fresh + 1 by omega)]
  · simp [Gate.wellFormed, Gate.inputs, Gate.outputs, (show fresh < cap by omega), room,
      result, disjoint.1.symm, disjoint.2.symm]

private theorem not_via_purify_nor (a l r b : Value)
    (copies : Gate.acceptsPurify a l r = true) (negate : Gate.acceptsNor l r b = true) :
    Gate.acceptsNot a b = true := by
  revert copies negate
  cases a <;> cases l <;> cases r <;> cases b <;> decide

theorem notGates_correct (values : List Value) (input fresh output : Nat)
    (accepted : ∀ g ∈ notGates input fresh output, g.accepts values = true) :
    Gate.acceptsNot (Gate.read values input) (Gate.read values output) = true :=
  not_via_purify_nor _ _ _ _
    (accepted (.purify input fresh (fresh + 1)) (List.mem_cons_self ..))
    (accepted (.nor fresh (fresh + 1) output) (List.mem_cons_of_mem _ (List.mem_cons_self ..)))

def copyGates (input fresh output : Nat) : List Gate :=
  notGates input fresh (fresh + 2) ++ notGates (fresh + 2) (fresh + 3) output

theorem copyGates_outputs (input fresh output : Nat) :
    (copyGates input fresh output).flatMap Gate.outputs = List.range' fresh 5 ++ [output] := by
  simp only [copyGates, List.flatMap_append, notGates_outputs, List.range'_succ, List.range'_zero,
    List.cons_append, List.nil_append]

theorem copyGates_wellFormed {input fresh output cap : Nat} (ready : input < fresh)
    (room : fresh + 4 < cap) (result : output < cap)
    (disjoint : output ≠ fresh + 3 ∧ output ≠ fresh + 4) :
    ∀ g ∈ copyGates input fresh output, g.wellFormed cap = true := by
  intro g hg
  rcases List.mem_append.mp hg with first | second
  · exact notGates_wellFormed ready (by omega) (by omega) ⟨by omega, by omega⟩ g first
  · exact notGates_wellFormed (by omega) (by omega) result disjoint g second

theorem copyGates_base (input fresh output : Nat) :
    ∀ g ∈ copyGates input fresh output, g.baseGate = true := by
  simp [copyGates, notGates, Gate.baseGate]

theorem copyGates_correct (values : List Value) (input fresh output : Nat)
    (accepted : ∀ g ∈ copyGates input fresh output, g.accepts values = true) :
    Refines (Gate.read values input) (Gate.read values output) :=
  doubleNot_refines _ _ _
    (notGates_correct values input fresh (fresh + 2) (fun g hg => accepted g (List.mem_append_left _ hg)))
    (notGates_correct values (fresh + 2) (fresh + 3) output (fun g hg => accepted g (List.mem_append_right _ hg)))

def compareSize : Nat := 11

def compareLow (fresh : Nat) : Nat := fresh + 6

def compareHigh (fresh : Nat) : Nat := fresh + 10

def compareGates (a b fresh : Nat) : List Gate :=
  notGates a fresh (fresh + 2) ++ (notGates b (fresh + 3) (fresh + 5) ++
    ([.nor (fresh + 2) (fresh + 5) (compareLow fresh), .nor a b (fresh + 7)] ++
      notGates (fresh + 7) (fresh + 8) (compareHigh fresh)))

theorem compareGates_outputs (a b fresh : Nat) :
    (compareGates a b fresh).flatMap Gate.outputs = List.range' fresh compareSize := by
  simp only [compareGates, List.flatMap_append, notGates_outputs, List.flatMap_cons,
    Gate.outputs, compareSize, compareLow, compareHigh, List.range'_succ, List.range'_zero,
    List.cons_append, List.nil_append]

theorem compareGates_base (a b fresh : Nat) :
    ∀ g ∈ compareGates a b fresh, g.baseGate = true := by
  simp [compareGates, notGates, Gate.baseGate]

theorem compareGates_wellFormed {a b fresh cap : Nat} (al : a < fresh) (bl : b < fresh)
    (different : a ≠ b) (room : fresh + compareSize ≤ cap) :
    ∀ g ∈ compareGates a b fresh, g.wellFormed cap = true := by
  unfold compareSize at room
  intro g hg
  rcases List.mem_append.mp hg with na | afterA
  · exact notGates_wellFormed al (by omega) (by omega) ⟨by omega, by omega⟩ g na
  rcases List.mem_append.mp afterA with nb | afterB
  · exact notGates_wellFormed (by omega) (by omega) (by omega) ⟨by omega, by omega⟩ g nb
  rcases List.mem_append.mp afterB with nor | nh
  · rcases (show g = .nor (fresh + 2) (fresh + 5) (compareLow fresh) ∨
        g = .nor a b (fresh + 7) by simpa using nor) with rfl | rfl
    · simp [compareLow, Gate.wellFormed, Gate.inputs, Gate.outputs,
        (show fresh + 2 < cap by omega), (show fresh + 5 < cap by omega), (show fresh + 6 < cap by omega)]
    · simp [Gate.wellFormed, Gate.inputs, Gate.outputs, (show a < cap by omega),
        (show b < cap by omega), (show fresh + 7 < cap by omega), different,
        (show a ≠ fresh + 7 by omega), (show b ≠ fresh + 7 by omega)]
  · exact notGates_wellFormed (by omega) (by omega) (by unfold compareHigh; omega)
      ⟨by unfold compareHigh; omega, by unfold compareHigh; omega⟩ g nh

private theorem and_via_not_nor (a b na nb out : Value)
    (left : Gate.acceptsNot a na = true) (right : Gate.acceptsNot b nb = true)
    (result : Gate.acceptsNor na nb out = true) : Gate.acceptsAnd a b out = true := by
  revert left right result
  cases a <;> cases b <;> cases na <;> cases nb <;> cases out <;> decide

theorem compareGates_correct (values : List Value) (a b fresh : Nat)
    (accepted : ∀ g ∈ compareGates a b fresh, g.accepts values = true) :
    Gate.acceptsAnd (Gate.read values a) (Gate.read values b) (Gate.read values (compareLow fresh)) = true ∧
      acceptsOr (Gate.read values a) (Gate.read values b) (Gate.read values (compareHigh fresh)) = true := by
  have na := notGates_correct values a fresh (fresh + 2) (fun g hg => accepted g (List.mem_append_left _ hg))
  have nb := notGates_correct values b (fresh + 3) (fresh + 5) (fun g hg =>
    accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
  have low := accepted (.nor (fresh + 2) (fresh + 5) (compareLow fresh))
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ (List.mem_cons_self ..))))
  have highNor := accepted (.nor a b (fresh + 7))
    (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_cons_self ..)))))
  have highNot := notGates_correct values (fresh + 7) (fresh + 8) (compareHigh fresh) (fun g hg =>
    accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hg))))
  exact ⟨and_via_not_nor _ _ _ _ _ na nb low, or_via_nor_not _ _ _ _ highNor highNot⟩

end TFNP.PureCircuit
