import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnMesh

/-! # A monomial bound for grid precision -/

namespace TFNP.LinearFixpoint

open RationalCircuit LinearSystem

theorem sizeMeasure_pos (x : Instance) : 0 < x.sizeMeasure := by
  simp [Instance.sizeMeasure]

theorem clearedWidth_le (x : Instance) : CircuitRegionBounds.fieldWidth x.circuit *
    (CircuitRegionBounds.columns x.circuit+2) ≤ 87*x.sizeMeasure^2 := by
  let N := x.sizeMeasure
  have positive : 0 < N := sizeMeasure_pos x
  have gates := x.circuit.gates_length_le
  have columns : CircuitRegionBounds.columns x.circuit ≤ N := by
    unfold CircuitRegionBounds.columns N Instance.sizeMeasure
    omega
  have width : CircuitRegionBounds.fieldWidth x.circuit ≤ 29*N := by
    unfold CircuitRegionBounds.fieldWidth N Instance.sizeMeasure
    omega
  exact (Nat.mul_le_mul width (show CircuitRegionBounds.columns x.circuit+2 ≤ 3*N by omega)).trans_eq (by ring)

theorem gridExponent_le_power (x : Instance) (square : x.circuit.inputs.length = x.circuit.outputs.length) :
    gridExponent x.circuit ≤ 1200*x.sizeMeasure^4 := by
  let N := x.sizeMeasure
  let W := 3*(N+8)+2
  let C := W*(N+2)
  have positive : 0 < N := sizeMeasure_pos x
  have nOne : 1 ≤ N := positive
  have p23 : N^2 ≤ N^3 := Nat.pow_le_pow_right positive (by decide)
  have p34 : N^3 ≤ N^4 := Nat.pow_le_pow_right positive (by decide)
  have p13 : N ≤ N^3 := by
    simpa only [pow_one] using Nat.pow_le_pow_right positive (show 1 ≤ 3 by decide)
  have one3 : 1 ≤ N^3 := Nat.one_le_pow 3 _ nOne
  have w : W ≤ 29*N := by unfold W; omega
  have big : C ≤ 87*N^2 :=
    (Nat.mul_le_mul w (show N+2 ≤ 3*N by omega)).trans_eq (by ring)
  have e : amplificationExponent N C ≤ 179*N^3 := by
    have first := Nat.mul_le_mul_right N (Nat.add_le_add_left big N)
    rw [show (N+87*N^2)*N = N^2+87*N^3 by ring] at first
    unfold amplificationExponent
    omega
  have scaled := Nat.mul_le_mul (show 5*N+1 ≤ 6*N by omega) e
  rw [show (6*N)*(179*N^3) = 1074*N^4 by ring] at scaled
  have pref := Nat.mul_le_mul w (show N+1 ≤ 2*N by omega)
  rw [show (29*N)*(2*N) = 58*N^2 by ring] at pref
  have cap := gridExponent_le_polynomial x square
  change gridExponent x.circuit ≤ N*N+2+rationalToleranceExponent (5*N) N W at cap
  unfold rationalToleranceExponent at cap
  rw [show N*N = N^2 by ring] at cap
  change gridExponent x.circuit ≤ N^2+2+((5*N+1)*amplificationExponent N C+1+W*(N+1)) at cap
  change gridExponent x.circuit ≤ 1200*N^4
  omega

def gridSlotWidth (c : Circuit) : Nat := gridExponent c+c.inputs.length+1

theorem gridSlot_dimension_fits (c : Circuit) : c.inputs.length < 2^gridSlotWidth c := by
  have less : c.inputs.length < 2^c.inputs.length := Nat.lt_two_pow_self
  exact less.trans_le (Nat.pow_le_pow_right (by decide) (by unfold gridSlotWidth; omega))

theorem gridSlot_side_fits (c : Circuit) : gridSide c ≤ (2 : Int)^gridSlotWidth c := by
  have bound : c.inputs.length ≤ 2^(c.inputs.length+1) :=
    Nat.le_trans (Nat.lt_two_pow_self (n := c.inputs.length)).le (Nat.pow_le_pow_right (by decide) (Nat.le_succ _))
  have total := Nat.mul_le_mul_right (gridMesh c) bound
  have equality : 2^(c.inputs.length+1)*gridMesh c = 2^gridSlotWidth c := by
    unfold gridMesh gridSlotWidth
    rw [← pow_add]
    congr 1
    omega
  rw [equality] at total
  unfold gridSide
  exact_mod_cast total

end TFNP.LinearFixpoint
