import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ComparisonEvaluation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleScaleBounds

/-! # Unconditional bounds and an exact equation at the mesa output -/

namespace TFNP.QuadraticKKT.Backpropagation

open StaircaseSmoothing LinearFixpoint

theorem clip_in_unit (a : Rat) : 0 ≤ clip a ∧ clip a ≤ 1 :=
  ⟨le_max_left ..,max_le zero_le_one (min_le_left ..)⟩

theorem GateEquations.output_in_unit {v offset : Nat → Rat} {base : Nat} {gates : List AffineGate}
    (steps : GateEquations v offset base gates) (index : Nat) (inside : index < gates.length) :
    0 ≤ v (base+index) ∧ v (base+index) ≤ 1 := by
  rw [steps index inside]
  exact clip_in_unit _

/-- The final buffer keeps every mesa lookup, including an unsafe probe,
in the interior range needed by the comparator stages. -/
theorem bufferedGate_evaluated (v offset : Nat → Rat) (input base : Nat) (noise : Rat)
    (range : 0 ≤ v input ∧ v input ≤ 1) (small : noise ≤ 1/8) (bounded : |offset base| ≤ noise)
    (steps : GateEquations v offset base [scaleGate input ⟨1,2⟩ ⟨1,4⟩]) :
    v base = 1/4+v input/2+offset base ∧
      1/4-noise ≤ v base ∧ v base ≤ 3/4+noise := by
  have eq := steps.head
  have eq' : v base = clip (1/4+v input/2+offset base) := by
    rw [eq,scaleGate_value]
    norm_num [Rational.toRat_eq_div]
    congr 1
    ring
  obtain ⟨lo,hi⟩ := abs_le.mp bounded
  rw [eq',clip,min_eq_right (by linarith only [hi,range.2,small]),
    max_eq_right (by linarith only [lo,range.1,small])]
  exact ⟨rfl,by linarith only [lo,range.1],by linarith only [hi,range.2]⟩

theorem evaluateMesaBlock_output (o : MesaOracle) (v offset : Nat → Rat) (base : Nat)
    (operands : Nat × Nat × Nat) (wires : List Nat) (noise : Rat) (small : noise ≤ 1/8)
    (bounded : ∀ i, |offset i| ≤ noise)
    (steps : GateEquations v offset base (evaluateMesaBlock o base operands wires).gates) :
    let bank := planeBank base operands o.coefficientWidth.length wires
    let choose := minBlock bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)
    let cap := (powerFor (2,o.coefficientWidth) : Rat)
    let gain := 4*cap/(o.scale.precision : Rat)
    let bias := -2*cap/(o.scale.precision : Rat)
    let out := v (evaluateMesaBlock o base operands wires).output
    bank.2.1 = base+bank.1.length →
    choose.next = bank.2.1+choose.gates.length →
    out = 1/4+clip (gain*v choose.output+bias+offset choose.next)/2+offset (choose.next+1) ∧
      1/4-noise ≤ out ∧ out ≤ 3/4+noise := by
  let bank := planeBank base operands o.coefficientWidth.length wires
  let choose := minBlock bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)
  let cap := powerFor (2,o.coefficientWidth)
  let gain : Rational := ⟨4*(cap : Int),o.scale.precision⟩
  let bias : Rational := ⟨-2*(cap : Int),o.scale.precision⟩
  let clamp := scaleGate choose.output gain bias
  let buffer := scaleGate choose.next ⟨1,2⟩ ⟨1,4⟩
  change GateEquations v offset base (bank.1++choose.gates++[clamp,buffer]) at steps
  change bank.2.1 = base+bank.1.length → choose.next = bank.2.1+choose.gates.length →
    v (choose.next+1) = 1/4+clip ((4*(cap : Rat)/(o.scale.precision : Rat))*v choose.output+
      (-2*(cap : Rat)/(o.scale.precision : Rat))+offset choose.next)/2+offset (choose.next+1) ∧
      1/4-noise ≤ v (choose.next+1) ∧ v (choose.next+1) ≤ 3/4+noise
  intro bankEnd chooseEnd
  rw [List.append_assoc] at steps
  have tail := steps.split.2
  rw [← bankEnd] at tail
  have pair := tail.split.2
  rw [← chooseEnd] at pair
  have first := pair.head
  have evaluated := bufferedGate_evaluated v offset choose.next (choose.next+1) noise
    (first ▸ clip_in_unit _) small (bounded (choose.next+1)) pair.tail
  have value : v choose.next = clip ((4*(cap : Rat)/(o.scale.precision : Rat))*v choose.output+
      (-2*(cap : Rat)/(o.scale.precision : Rat))+offset choose.next) := by
    rw [first,scaleGate_value]
    norm_num [gain,bias,Rational.toRat_eq_div]
  rw [value] at evaluated
  exact evaluated

end TFNP.QuadraticKKT.Backpropagation
