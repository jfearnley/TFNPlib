import TFNP.Reductions.QuadraticKKTToLocalOpt.Grid
import TFNP.Reductions.LinearFixpointToEndOfLine.LinearEvaluation
import TFNP.Problems.LocalOpt

/-! # Certified exact recovery from the succinct grid state -/

namespace TFNP.QuadraticKKT.GridSearch

open PTime PTime.Encoding RationalCircuit LinearFixpoint LinearSystem ContinuousLocalOpt

structure GridSample where
  circuit : Circuit
  point : List Rational
  mesh : Nat
  valid : Bool
  deriving BinaryEncoding

abbrev RecoveryInput := QuadraticKKT.Instance × LocalOpt.Answer

def prepareSampleFrom (input : RecoveryInput × Grid) : GridSample :=
  let ((g, answer), grid) := input
  let wires := match answer with | .vertex w => w | .invalidInstance => []
  ⟨descentCircuit g, samplePoint grid.mesh (grid.decode wires), grid.mesh, g.valid⟩

def prepareSample (input : RecoveryInput) : GridSample :=
  prepareSampleFrom (input,makeGrid input.1)

def recoveryInstance (input : RecoveryInput) : QuadraticKKT.Instance := input.1

def evaluationInput (s : GridSample) : LinearEvaluationInput := (s.circuit,s.point,s.mesh)

def regionInput (input : GridSample × List Rational) : IntegerRecoveryInput :=
  let (s, values) := input
  let rows := computeDenseConstraints (s.circuit,values)
  denseRecoveryWithTicks (rows,s.point ++ values,circuitFieldTicks s.circuit)

def finishSample (input : GridSample × List Rational) : QuadraticKKT.Answer :=
  let (s, values) := input
  if s.valid then .point (values.take s.circuit.inputs.length) else .invalidInstance

def recoverGrid (input : RecoveryInput) : QuadraticKKT.Answer :=
  let sample := prepareSample input
  let values := evaluateLinearAtScale (evaluationInput sample)
  let corrected := integerRecoveryProgram (regionInput (sample,values))
  finishSample (sample,corrected)

private theorem sample_unit (m : Nat) (pos : 0 < m) (p : List Nat) (h : ∀ k ∈ p, k ≤ m) :
    (samplePoint m p).all inUnit = true := by
  apply List.all_eq_true.mpr
  intro q hq
  obtain ⟨k, member, rfl⟩ := List.mem_map.mp hq
  rw [inUnit_iff]
  refine ⟨Rational.normalize_valid _, ?_⟩
  rw [Rational.normalize_toRat, Rational.toRat_eq_div]
  change 0 ≤ ((k : Int) : Rat) / m ∧ ((k : Int) : Rat) / m ≤ 1
  rw [Int.cast_natCast]
  have den : (0 : Rat) < m := by exact_mod_cast pos
  exact ⟨div_nonneg (Nat.cast_nonneg _) den.le, (div_le_one den).mpr (by exact_mod_cast h k member)⟩

private theorem sample_denominator (m : Nat) (p : List Nat) (q : Rational) (hq : q ∈ samplePoint m p) :
    q.denominator ∣ m := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp hq
  let raw : Rational := ⟨Int.ofNat v, m⟩
  have normal := (Rational.fields_of_valid raw.normalize (Rational.normalize_valid _)).2
  rw [Rational.normalize_toRat] at normal
  simp only [raw, Rational.toRat, Rat.mkRat_eq_divInt] at normal
  have relation := Rat.den_dvd (Int.ofNat v) (Int.ofNat m)
  change ((Rat.divInt (Int.ofNat v) (m : Int)).den : Int) ∣ (m : Int) at relation
  rw [normal] at relation
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr relation

private theorem recoverGrid_eq (g : QuadraticKKT.Instance) (valid : g.valid = true) (w : Bits)
    (width : (prepareSample (g,.vertex w)).point.length = (descentCircuit g).inputs.length)
    (unit : (prepareSample (g,.vertex w)).point.all inUnit = true)
    (positive : 0 < (makeGrid g).mesh)
    (divides : ∀ q ∈ (prepareSample (g,.vertex w)).point, q.denominator ∣ (makeGrid g).mesh) :
    recoverGrid (g,.vertex w) =
      QuadraticKKT.recover (g,recoverCircuitAnswer (descentCircuit g) (prepareSample (g,.vertex w)).point) := by
  let sample := prepareSample (g,.vertex w)
  let c := descentCircuit g
  have trace : evaluateLinearAtScale (evaluationInput sample) = c.evaluate sample.point :=
    evaluateLinearAtScale_eq c (descentCircuit_valid g valid) (descentCircuit_linear g)
      sample.point width unit (makeGrid g).mesh positive divides
  change finishSample (sample,integerRecoveryProgram (regionInput
    (sample,evaluateLinearAtScale (evaluationInput sample)))) = _
  rw [trace, integerRecoveryProgram_eq]
  have region : regionInput (sample,c.evaluate sample.point) =
      denseRecoveryInput (computeDenseConstraints (c,c.evaluate sample.point))
        (sample.point ++ c.evaluate sample.point) (CircuitRegionBounds.fieldWidth c) := by
    change denseRecoveryWithTicks (computeDenseConstraints (c,c.evaluate sample.point),
      sample.point ++ c.evaluate sample.point,circuitFieldTicks c) = _
    rw [denseRecoveryWithTicks_eq, circuitFieldTicks_length]
  rw [region]
  have usable : sample.valid = true := valid
  simp only [finishSample, usable, recoverCircuitAnswer, QuadraticKKT.recover, valid, ↓reduceIte]
  rfl

theorem recoverGrid_correct (g : QuadraticKKT.Instance) (valid : g.valid = true) (w : Bits)
    (stable : (makeGrid g).cost ((makeGrid g).decode w) ≤
      (makeGrid g).cost ((makeGrid g).decode (Grid.next (makeGrid g,w)))) :
    QuadraticKKT.IsSolution g (recoverGrid (g,.vertex w)) := by
  let grid := makeGrid g
  let p := grid.decode w
  let sample := samplePoint grid.mesh p
  have width : sample.length = g.linear.length := by
    simp only [sample, samplePoint_length, p, grid.decode_length, grid, makeGrid_dimension]
  have mesh : grid.mesh = gridMesh (descentCircuit g) := makeGrid_mesh g
  have positive : 0 < grid.mesh := mesh ▸ gridMesh_positive _
  have unit := sample_unit grid.mesh positive p (grid.decode_bounded w)
  have divides (q : Rational) (h : q ∈ sample) : q.denominator ∣ grid.mesh :=
    sample_denominator grid.mesh p q h
  rw [recoverGrid_eq g valid w (width.trans (descentCircuit_inputCount g).symm) unit positive divides]
  apply gridMinimum_recovers g valid sample width unit (mesh ▸ divides)
  have min := coordinate_minimum g valid w stable
  have coordinates := Grid.point_coordinates g w
  change (fun i => (read sample i).toRat) = (fun i => (coordinateAt p i : Rat) / grid.mesh) at coordinates
  dsimp only
  have atCoordinate (i : Nat) : (read sample i).toRat =
      (coordinateAt p i : Rat) / grid.mesh := congrFun coordinates i
  have sameLength : sample.length = p.length := samplePoint_length ..
  simp only [atCoordinate, ← mesh, sameLength]
  exact min

theorem recoverGrid_invalid (g : QuadraticKKT.Instance) (invalid : g.valid = false) (a : LocalOpt.Answer) :
    recoverGrid (g,a) = .invalidInstance := by
  simp only [recoverGrid, finishSample, prepareSample, prepareSampleFrom, invalid, Bool.false_eq_true, ↓reduceIte]

end TFNP.QuadraticKKT.GridSearch
