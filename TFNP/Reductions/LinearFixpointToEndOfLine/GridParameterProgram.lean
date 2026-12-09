import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnMesh
import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledParameters
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth

/-!
# Size-controlled construction of grid parameters

Unary lists express polynomial exponents. The only exponentiations
multiply once per list entry. Their binary results are the mesh,
the denominator for linear-circuit evaluation, and its signed modulus.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit LinearSystem

private def units (xs : List α) : List Unit := xs.map fun _ => ()

private def twice (xs : List Unit) : List Unit := xs ++ xs

private def times (xs ys : List Unit) : List Unit := xs.flatMap fun _ => ys

@[simp] private theorem units_length (xs : List α) : (units xs).length = xs.length := by
  simp [units]

@[simp] private theorem twice_length (xs : List Unit) : (twice xs).length = 2 * xs.length := by
  simp [twice, two_mul]

@[simp] private theorem times_length (xs ys : List Unit) : (times xs ys).length = xs.length * ys.length := by
  simp [times, List.length_flatMap]

private theorem magnitudeWidth_length (n : Nat) : (magnitudeWidth n).length = Rational.bitCount n := by
  rw [magnitudeWidth, Rational.bitCount]
  split
  · rfl
  · rw [List.length_cons, magnitudeWidth_length (n/2)]
termination_by n

private def gateMeasureTicks : Gate → List Unit
  | .constant r => [(),(),(),(),()] ++ twice (magnitudeWidth r.numerator.natAbs) ++
      twice (magnitudeWidth r.denominator)
  | _ => [()]

private theorem gateMeasureTicks_length (g : Gate) : (gateMeasureTicks g).length = g.measure := by
  cases g <;> simp [gateMeasureTicks,Gate.measure, Rational.encodedLength,magnitudeWidth_length]
  omega

def measureTicks (c : Circuit) : List Unit := c.gates.flatMap gateMeasureTicks

theorem measureTicks_length (c : Circuit) : (measureTicks c).length = c.measure := by
  simp only [measureTicks,List.length_flatMap,List.map_congr_left (fun a _ => gateMeasureTicks_length a),Circuit.measure,
    circuitMeasure]
  rw [List.sum_eq_foldl, List.foldl_map]

def meshTicks (c : Circuit) : List Unit :=
  let inputs := units c.inputs
  let gates := units c.gates
  let outputs := units c.outputs
  let measure := measureTicks c
  let rows := twice inputs ++ twice gates ++ outputs ++ twice outputs
  let columns := inputs ++ gates
  let fieldBlock := measure ++ [(),(),(),(),(),(),(),()]
  let field := fieldBlock ++ twice fieldBlock ++ [(),()]
  let scaled := times field (() :: () :: columns)
  let amplification := times (columns ++ scaled) columns ++ scaled ++ twice columns ++ [(),()]
  times (() :: measure) gates ++ [(),()] ++ times (() :: rows) amplification ++ [()] ++ times field (() :: columns)

theorem meshTicks_length (c : Circuit) : (meshTicks c).length = gridExponent c := by
  simp only [meshTicks, List.length_append, List.length_cons, List.length_nil, times_length, twice_length, units_length,
    measureTicks_length, gridExponent, Circuit.lipschitzExponent, rationalToleranceExponent, amplificationExponent,
    CircuitRegionBounds.rows, CircuitRegionBounds.columns, CircuitRegionBounds.fieldWidth]
  ring

def scaleParameters (c : Circuit) : Nat × Nat × Nat :=
  let mesh := powerFor (2,meshTicks c)
  let gates := units c.gates
  let measure := measureTicks c
  let scale := powerFor (mesh * literalDenominatorProduct c, gates)
  let modulus := 2 * scale * powerFor (2,times (measure ++ gates) gates)
  (mesh,scale,modulus)

theorem scaleParameters_eq (c : Circuit) :
    scaleParameters c = (gridMesh c,traceScale c (gridMesh c),traceModulus c (gridMesh c)) := by
  simp [scaleParameters,powerFor_eq,meshTicks_length,measureTicks_length,gridMesh,traceScale,traceModulus]

ptime_compile meshTicks
ptime_compile scaleParameters

end TFNP.LinearFixpoint
