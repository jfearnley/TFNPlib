import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ClippedCircuit

/-! # Backward propagation of a linear form through the clipping slopes -/

namespace TFNP.QuadraticKKT.Backpropagation

open scoped BigOperators

def pairing (n : Nat) (coefficients values : Nat → Rat) : Rat :=
  ∑ j ∈ Finset.range n, coefficients j * values j

/-- Add the contribution from the gate output to its two earlier wires.
Repeated input wires receive both contributions. -/
def adjointStep (g : AffineGate) (slope : Rat) (i : Nat)
    (coefficients : Nat → Rat) : Nat → Rat :=
  fun j => coefficients j + coefficients i*slope *
    ((if g.left = j then g.leftWeight.toRat else 0) +
     (if g.right = j then g.rightWeight.toRat else 0))

private theorem selected_sum (i wire : Nat) (h : wire < i) (a : Rat) (x : Nat → Rat) :
    (∑ j ∈ Finset.range i, (if wire = j then a else 0) * x j) = a * x wire := by
  have mem : wire ∈ Finset.range i := Finset.mem_range.mpr h
  calc
    _ = ∑ j ∈ Finset.range i, if j = wire then a*x wire else 0 := by
      apply Finset.sum_congr rfl
      intro j _
      by_cases eq : j = wire
      · subst j
        simp
      · simp [eq, Ne.symm eq]
    _ = _ := by simp [mem]

theorem pairing_enterSlope (g : AffineGate) (slope : Rat) (i : Nat)
    (left : g.left < i) (right : g.right < i) (coefficients x : Nat → Rat) :
    pairing (i+1) coefficients (enterSlope g slope i x) =
      pairing i (adjointStep g slope i coefficients) x := by
  have before :
      (∑ j ∈ Finset.range i, coefficients j * (enterSlope g slope i x) j) =
        ∑ j ∈ Finset.range i, coefficients j * x j := by
    apply Finset.sum_congr rfl
    intro j member
    rw [enterSlope, Function.update_of_ne (Nat.ne_of_lt (Finset.mem_range.mp member))]
  have after :
      (∑ j ∈ Finset.range i, (adjointStep g slope i coefficients) j * x j) =
      (∑ j ∈ Finset.range i, coefficients j*x j) +
        coefficients i*slope * (g.leftWeight.toRat*x g.left + g.rightWeight.toRat*x g.right) := by
    simp only [adjointStep, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
    rw [selected_sum i g.left left, selected_sum i g.right right]
  rw [pairing, pairing, Finset.sum_range_succ, before, after, enterSlope, Function.update_self]
  unfold AffineGate.linear
  ring

def adjointSlope : List SlopeStage → Nat → (Nat → Rat) → (Nat → Rat)
  | [], _, a => a
  | s :: ss, i, a => adjointStep s.gate s.slopes.mean i (adjointSlope ss (i+1) a)

def orderedStages : List SlopeStage → Nat → Prop
  | [], _ => True
  | s :: ss, i => s.gate.left < i ∧ s.gate.right < i ∧ orderedStages ss (i+1)

theorem pairing_meanSlope (ss : List SlopeStage) (i : Nat) (order : orderedStages ss i)
    (a x : Nat → Rat) :
    pairing (i+ss.length) a (meanSlope ss i x) = pairing i (adjointSlope ss i a) x := by
  induction ss generalizing i x with
  | nil => rfl
  | cons s ss ih =>
    obtain ⟨left, right, tail⟩ := order
    simp only [List.length_cons, meanSlope, adjointSlope]
    rw [show i + (ss.length+1) = i+1+ss.length by omega, ih (i+1) tail]
    exact pairing_enterSlope s.gate s.slopes.mean i left right _ x

end TFNP.QuadraticKKT.Backpropagation
