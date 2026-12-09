import TFNP.Problems.Brouwer
import TFNP.Problems.KuhnSperner.Semantics
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.WeightedColor

/-! # Nonlinear Brouwer displacement colors on the ordered simplex -/

namespace TFNP.Brouwer

open ContinuousLocalOpt Kuhn RationalCircuit LinearFixpoint

def Instance.gridSide (x : Instance) : Nat := x.circuit.inputs.length * x.mesh

def gridColorInput (input : Instance × List Nat) : WeightedColorInput :=
  (input.1.circuit, input.1.mesh, input.2)

theorem gridColor_correct (x : Instance) (valid : x.valid = true)
    (p : Fin x.circuit.inputs.length → Int) (inDomain : InOrderedSimplex x.gridSide p) :
    weightedColor (gridColorInput (x, KuhnSperner.pointWeights p)) = (gridColor x.circuit x.mesh p).val := by
  have facts := valid
  simp only [Instance.valid, Bool.and_eq_true_iff, decide_eq_true_eq, beq_iff_eq] at facts
  have meshPositive : 0 < x.mesh := facts.1.1.1.2
  let c := x.circuit
  let coords := gridCoordinates x.mesh p
  let qs := samplePoint x.mesh coords
  have width : qs.length = c.inputs.length := by simp [qs, coords, gridCoordinates, c]
  have canonical (r : Rational) (h : r ∈ qs) : r.valid = true :=
    List.all_eq_true.mp (samplePoint_valid ..) r h
  have evaluation := evaluateWeighted_eq c qs x.weights facts.1.1.1.1.1 width canonical
  have outputsPos (i : Fin c.inputs.length) : 0 < (onOutput c (c.evaluate qs) i.val).denominator :=
    ((Rational.valid_iff _).mp (clamp_valid (c.evaluated_read_valid _ _))).1
  have coordinates : (KuhnSperner.pointWeights p).map (fun w => min x.mesh w) = coords := by
    simp only [KuhnSperner.pointWeights, gridCoordinates, coords, List.map_ofFn]
    rfl
  unfold gridColorInput weightedColor weightedColorTraceInput finishWeightedColor
  dsimp only
  rw [coordinates, evaluation]
  exact displacementLabel_eq_gridColor c x.mesh meshPositive p inDomain _ outputsPos (fun _ => rfl)

end TFNP.Brouwer
