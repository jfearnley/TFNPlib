import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnSampling
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnDirectedGrid
import TFNP.Reductions.LinearFixpointToEndOfLine.Constraints
import TFNP.Reductions.LinearFixpointToEndOfLine.RationalFeasibility
import TFNP.Problems.LinearFixpoint

/-!
# Choosing the fixed-point grid precision

Choose one dyadic mesh for the circuit, using bounds that hold for
every trace-selected region. A grid endpoint then yields a sample
with the precision required by rational feasibility.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt LinearSystem

def CircuitRegionBounds.columns (c : Circuit) : Nat := c.inputs.length + c.gates.length

def CircuitRegionBounds.rows (c : Circuit) : Nat :=
  2*c.inputs.length + 2*c.gates.length + 3*c.outputs.length

def CircuitRegionBounds.fieldWidth (c : Circuit) : Nat := 3 * (c.measure + 8) + 2

def rationalToleranceExponent (rows columns width : Nat) : Nat :=
  (rows+1) * amplificationExponent columns (width*(columns+2)) + 1 + width*(columns+1)

theorem rationalSampleTolerance_dyadic (rows columns width : Nat) :
    rationalSampleTolerance rows columns width = 1 / (2 : Rat)^rationalToleranceExponent rows columns width := by
  simp only [rationalSampleTolerance, sampleTolerance, rationalToleranceExponent, pow_add, div_div]

def gridExponent (c : Circuit) : Nat :=
  c.lipschitzExponent + 2 +
    rationalToleranceExponent (CircuitRegionBounds.rows c) (CircuitRegionBounds.columns c)
      (CircuitRegionBounds.fieldWidth c)

def gridMesh (c : Circuit) : Nat := 2^gridExponent c

theorem gridMesh_positive (c : Circuit) : 0 < gridMesh c := Nat.two_pow_pos _

def gridSide (c : Circuit) : Int := (c.inputs.length : Int) * gridMesh c

theorem gridSide_positive (c : Circuit) (dimension : 0 < c.inputs.length) : 0 < gridSide c := by
  unfold gridSide
  exact mul_pos (by exact_mod_cast dimension) (by exact_mod_cast gridMesh_positive c)

def gridColorFamily (c : Circuit) (dimension : 0 < c.inputs.length) :
    Kuhn.ColorFamily c.inputs.length (gridSide c) :=
  Kuhn.ColorFamily.fromColor c.inputs.length (gridSide c) (gridSide_positive c dimension).le
    (gridColor c (gridMesh c)) (gridColor_isSperner dimension c _ (gridMesh_positive c))

theorem residual_tol_mesh (c : Circuit) (rows : Nat) (bound : rows ≤ CircuitRegionBounds.rows c) :
    ((2 : Rat)^c.lipschitzExponent + 2) / (gridMesh c : Rat) ≤
      rationalSampleTolerance rows (CircuitRegionBounds.columns c) (CircuitRegionBounds.fieldWidth c) := by
  let n := CircuitRegionBounds.columns c
  let w := CircuitRegionBounds.fieldWidth c
  let e := c.lipschitzExponent
  let k := rationalToleranceExponent (CircuitRegionBounds.rows c) n w
  have denominator : (gridMesh c : Rat) = (2 : Rat)^(e+2) * (2 : Rat)^k := by
    unfold gridMesh gridExponent
    push_cast
    exact pow_add _ _ _
  have oneLe : (1 : Rat) ≤ 2^e := one_le_pow₀ (by decide)
  have numerator : (2 : Rat)^e + 2 ≤ (2 : Rat)^(e+2) := by
    rw [pow_add]
    norm_num
    linarith
  have expLe : rationalToleranceExponent rows n w ≤ k := by
    unfold k rationalToleranceExponent
    gcongr
  have norm : (2 : Rat)^(e+2) ≠ 0 := pow_ne_zero _ (by decide)
  rw [denominator, rationalSampleTolerance_dyadic]
  calc
    _ ≤ (2 : Rat)^(e+2) / ((2 : Rat)^(e+2) * (2 : Rat)^k) :=
      div_le_div_of_nonneg_right numerator (by positivity)
    _ = 1 / (2 : Rat)^k := by rw [← div_div, div_self norm]
    _ ≤ _ := one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by decide) expLe)

theorem kuhnPoint_inUnit {n : Nat} (mesh : Nat) (positive : 0 < mesh)
    (s : Kuhn.Simplex n) (k : Fin (n+1)) : (kuhnPoint mesh s k).all inUnit = true := by
  apply List.all_eq_true.mpr
  intro q present
  obtain ⟨i, inside, eq⟩ := List.mem_iff_getElem.mp present
  have bounds : i < n := by simpa only [kuhnPoint, samplePoint_length, kuhnCoordinates_length] using inside
  let j : Fin n := ⟨i,bounds⟩
  have qRead : read (kuhnPoint mesh s k) i = q := by
    rw [RationalCircuit.read, List.getElem?_eq_getElem inside, Option.getD_some, eq]
  have qValid := List.all_eq_true.mp (samplePoint_valid mesh (kuhnCoordinates mesh s k)) q present
  apply (inUnit_iff q).mpr
  refine ⟨qValid, ?_⟩
  rw [← qRead, kuhnPoint, samplePoint_read _ _ _ ((kuhnCoordinates_length mesh s k).symm ▸ bounds)]
  change 0 ≤ (coordinateAt (kuhnCoordinates mesh s k) j.val : Rat) / mesh ∧
    (coordinateAt (kuhnCoordinates mesh s k) j.val : Rat) / mesh ≤ 1
  rw [kuhnCoordinates_at]
  have den : (0 : Rat) < mesh := by exact_mod_cast positive
  refine ⟨div_nonneg (Nat.cast_nonneg _) den.le, (div_le_iff₀ den).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast Nat.min_le_left mesh _

def gridEndpointPoint (c : Circuit) (cell : Kuhn.GridCell c.inputs.length (gridSide c)) : List Rational :=
  kuhnPoint (gridMesh c) cell.simplex 0

theorem gridEndpoint_sample (c : Circuit) (dimension : 0 < c.inputs.length)
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (square : c.inputs.length = c.outputs.length)
    (cell : Kuhn.GridCell c.inputs.length (gridSide c)) (outgoing : Bool)
    (notStart : cell ≠ Kuhn.GridCell.start c.inputs.length (gridSide c))
    (broken : (cell.step (gridColorFamily c dimension) (gridSide_positive c dimension) outgoing).step
      (gridColorFamily c dimension) (gridSide_positive c dimension) (!outgoing) ≠ cell) :
    let point := gridEndpointPoint c cell
    point.length = c.inputs.length ∧ point.all inUnit = true ∧
      ∀ i < c.outputs.length,
        |(onOutput c (c.evaluate point) i).toRat - (read point i).toRat| ≤
          rationalSampleTolerance (computeConstraints (c,c.evaluate point)).length
            (CircuitRegionBounds.columns c) (CircuitRegionBounds.fieldWidth c) := by
  obtain ⟨top, full⟩ := cell.break_is_full (gridColorFamily c dimension) (gridSide_positive c dimension)
    outgoing notStart broken
  rcases cell with ⟨n,bound,s,domain⟩
  change n = c.inputs.length at top
  subst n
  have high : (gridColorFamily c dimension).color c.inputs.length bound = gridColor c (gridMesh c) :=
    Kuhn.ColorFamily.fromColor_top _ _ _ _ _
  have fully : Function.Surjective (kuhnColor c (gridMesh c) s) := by
    change (s.labels ((gridColorFamily c dimension).color c.inputs.length bound)).Panchromatic at full
    rw [high] at full
    exact full
  let p := kuhnPoint (gridMesh c) s 0
  refine ⟨by simp [gridEndpointPoint, kuhnPoint], kuhnPoint_inUnit _ (gridMesh_positive c) _ _, ?_⟩
  intro i hi
  exact (kuhnColor_residual domain c valid linear square rfl _ (gridMesh_positive c) 0 fully i hi).trans
    (residual_tol_mesh c _ (computeConstraints_length_le c (c.evaluate p)))

theorem gridExponent_le_polynomial (x : Instance) (square : x.circuit.inputs.length = x.circuit.outputs.length) :
    gridExponent x.circuit ≤ x.sizeMeasure * x.sizeMeasure + 2 +
      rationalToleranceExponent (5 * x.sizeMeasure) x.sizeMeasure (3 * (x.sizeMeasure + 8) + 2) := by
  let c := x.circuit
  have gates := c.gates_length_le
  have columnBound : CircuitRegionBounds.columns c ≤ x.sizeMeasure := by
    simp only [CircuitRegionBounds.columns, Instance.sizeMeasure]
    change c.inputs.length + c.gates.length ≤ c.measure + c.inputs.length + 1
    omega
  have rowBound : CircuitRegionBounds.rows c ≤ 5 * x.sizeMeasure := by
    change 2*c.inputs.length+2*c.gates.length+3*c.outputs.length ≤
      5*(c.measure+c.inputs.length+1)
    have outWidth : c.outputs.length = c.inputs.length := square.symm
    rw [outWidth]
    omega
  have measureBound : c.measure+1 ≤ x.sizeMeasure := by simp [Instance.sizeMeasure,c]
  have gateBound : c.gates.length ≤ x.sizeMeasure := gates.trans (by change c.measure ≤ c.measure+c.inputs.length+1; omega)
  have fieldBound : CircuitRegionBounds.fieldWidth c ≤ 3*(x.sizeMeasure+8)+2 := by
    unfold CircuitRegionBounds.fieldWidth
    gcongr
    exact (Nat.le_succ _).trans measureBound
  have lip : c.lipschitzExponent ≤ x.sizeMeasure * x.sizeMeasure :=
    Nat.mul_le_mul measureBound gateBound
  have prec : rationalToleranceExponent (CircuitRegionBounds.rows c) (CircuitRegionBounds.columns c)
      (CircuitRegionBounds.fieldWidth c) ≤
    rationalToleranceExponent (5*x.sizeMeasure) x.sizeMeasure (3*(x.sizeMeasure+8)+2) := by
    unfold rationalToleranceExponent amplificationExponent
    gcongr
  exact Nat.add_le_add (Nat.add_le_add_right lip 2) prec

end TFNP.LinearFixpoint
