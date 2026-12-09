import TFNP.Problems.LinearFixpoint
import TFNP.Data.Circuit.RationalTrace.Blocks

/-! # Multiplication weights of piecewise-linear circuits -/

namespace TFNP.LinearFixpoint

open RationalCircuit

theorem linearGates_of_block (gates : List Gate) (linear : LinearBlock 0 gates) :
    gates.all (linearGate gates) = true := by
  have literal (i : Nat) (h : LiteralAt 0 gates i) : isLiteral gates i = true := by
    obtain ⟨q, _, readGate⟩ := h
    rw [Nat.sub_zero] at readGate
    simp only [isLiteral, readGate]
  apply List.all_eq_true.mpr
  intro gate member
  cases gate <;> try rfl
  rename_i a b
  simp only [linearGate, Bool.or_eq_true]
  exact (linear a b member).imp (literal a) (literal b)

private theorem literal_weight (c : Circuit) (valid : c.valid = true) {i : Nat} (hi : i < c.gates.length)
    (literal : isLiteral c.gates i = true) : readWeight (evaluateWeights [] c.gates) i = 1 := by
  rw [c.evaluatedWeight valid hi]
  simp only [isLiteral, List.getElem?_eq_getElem hi] at literal
  cases h : c.gates[i] <;> simp [h, Gate.weight] at literal ⊢

theorem linearWeight_le (c : Circuit) (valid : c.valid = true)
    (linear : c.gates.all (linearGate c.gates) = true) :
    ∀ i < c.gates.length, readWeight (evaluateWeights [] c.gates) i ≤ i + 1 := by
  have gateOrder := valid
  simp only [Circuit.valid, Bool.and_eq_true] at gateOrder
  intro i
  induction i using Nat.strong_induction_on with
  | ind i prior =>
    intro hi
    have ready := validGates_ready_at c.inputs.length 0 c.gates gateOrder.1 hi
    rw [Nat.zero_add] at ready
    have linearHere := List.all_eq_true.mp linear _ (List.getElem_mem hi)
    let weights := readWeight (evaluateWeights [] c.gates)
    have earlier (j : Nat) (hj : j < i) : weights j ≤ i := by
      have h := prior j hj (hj.trans hi)
      exact h.trans (Nat.succ_le_of_lt hj)
    have maxBound (a b : Nat) (bounds : a < i ∧ b < i) : max (weights a) (weights b) ≤ i + 1 :=
      (max_le (earlier a bounds.1) (earlier b bounds.2)).trans (Nat.le_succ _)
    rw [c.evaluatedWeight valid hi]
    cases h : c.gates[i] with
    | input port => exact Nat.succ_le_succ (Nat.zero_le _)
    | constant q => exact Nat.succ_le_succ (Nat.zero_le _)
    | add a b => exact maxBound a b (by simpa only [h, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready)
    | sub a b => exact maxBound a b (by simpa only [h, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready)
    | min a b => exact maxBound a b (by simpa only [h, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready)
    | max a b => exact maxBound a b (by simpa only [h, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] using ready)
    | mul a b =>
      simp only [h, Gate.ready, Bool.and_eq_true, decide_eq_true_eq] at ready
      simp only [h, linearGate, Bool.or_eq_true] at linearHere
      change weights a + weights b ≤ i + 1
      rcases linearHere with left | right
      · have wa : weights a = 1 := literal_weight c valid (ready.1.trans hi) left
        have wb := earlier b ready.2
        omega
      · have wa := earlier a ready.1
        have wb : weights b = 1 := literal_weight c valid (ready.2.trans hi) right
        omega

/-- A valid square circuit with literal-only multiplication passes the
LinearFixpoint weight check when supplied its computed weights. -/
theorem valid_evaluatedWeights (c : Circuit) (valid : c.valid = true)
    (square : c.inputs.length = c.outputs.length) (linear : c.gates.all (linearGate c.gates) = true) :
    (Instance.mk c (evaluateWeights [] c.gates)).valid = true := by
  have weights := c.checkWeights_evaluated valid (fun i hi => by
    have small := linearWeight_le c valid linear i hi
    have one := Nat.succ_le_of_lt hi
    have cap : c.gates.length + 1 ≤ c.weightLimit := by
      unfold Circuit.weightLimit
      exact Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    exact small.trans (one.trans ((Nat.le_succ _).trans cap)))
  simp only [Instance.valid, weights, square, beq_self_eq_true, linear, Bool.and_self]

private def findWeight (wanted : Nat) : List Nat → Nat
  | [] => 1
  | candidate :: rest => if wanted == candidate then candidate else findWeight wanted rest

private theorem findWeight_eq (wanted : Nat) (choices : List Nat) (present : wanted ∈ choices) :
    findWeight wanted choices = wanted := by
  induction choices with
  | nil => simp at present
  | cons c cs ih =>
    by_cases eq : wanted = c
    · simp [findWeight, eq]
    · simp only [findWeight, beq_iff_eq, eq, ↓reduceIte]
      exact ih ((List.mem_cons.mp present).resolve_left eq)

private def weightsFrom (choices before : List Nat) : List Gate → List Nat
  | [] => []
  | gate :: gs =>
    let width := findWeight (gate.weight (readWeight before)) choices
    width :: weightsFrom choices (before ++ [width]) gs

private theorem weightsFrom_eq (choices before : List Nat) (gates : List Gate)
    (present : ∀ w ∈ evaluateWeights before gates, w ∈ choices) :
    weightsFrom choices before gates = evaluateWeights before gates := by
  induction gates generalizing before with
  | nil => rfl
  | cons gate rest ih =>
    let w := gate.weight (readWeight before)
    have head : w ∈ choices := present w (List.mem_cons_self ..)
    have tail : ∀ u ∈ evaluateWeights (before ++ [w]) rest, u ∈ choices :=
      fun u member => present u (List.mem_cons_of_mem _ member)
    change findWeight w choices :: weightsFrom choices (before ++ [findWeight w choices]) rest =
      w :: evaluateWeights (before ++ [w]) rest
    rw [findWeight_eq w choices head, ih _ tail]

/-- Compute the weights using the range available to a valid circuit whose
multiplications have a literal operand. Each new weight is drawn from a list
whose size depends only on the original circuit. -/
def computeLinearWeights (c : Circuit) : List Nat :=
  weightsFrom (List.range (c.gates.length + 2)) [] c.gates

theorem computeLinearWeights_eq (c : Circuit) (valid : c.valid = true)
    (linear : c.gates.all (linearGate c.gates) = true) : computeLinearWeights c = evaluateWeights [] c.gates := by
  apply weightsFrom_eq
  intro w member
  obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
  have index : i < c.gates.length := by simpa only [evaluateWeights_length] using hi
  have bound := linearWeight_le c valid linear i index
  rw [readWeight, List.getElem?_eq_getElem hi, Option.getD_some, eq] at bound
  exact List.mem_range.mpr (by omega)

ptime_compile computeLinearWeights

end TFNP.LinearFixpoint
