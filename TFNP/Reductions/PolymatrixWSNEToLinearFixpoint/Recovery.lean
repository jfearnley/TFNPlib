import TFNP.Data.Polymatrix.Agreement
import TFNP.Reductions.PolymatrixWSNEToLinearFixpoint.Circuit

/-! # Recovering a polymatrix equilibrium from a fixed point -/

namespace TFNP.Polymatrix

open RationalCircuit

/-- Any accepted fixed point of the game circuit yields a checked mixed
profile whose supported actions attain the maximal payoff. -/
theorem recoveredProfile_supported (g : Game) (valid : g.valid = true) (ε : Rational) (nonnegative : 0 ≤ ε.toRat)
    {point trace : List Rational} (accepted : LinearFixpoint.IsSolution (buildLinearFixpoint g) (.fixedPoint point trace)) :
    checkSupportedProfile ε.normalize g (recoverRows (g, point)) = true := by
  let circuit := gameCircuit g
  let values := fun j => (read (circuit.evaluate point) j).toRat
  let inputs := fun j => (read point j).toRat
  let p := fun i a => values (g.actionWire i a)
  let profile := recoverRows (g, point)
  obtain ⟨_, width, inputValid, fixed⟩ := LinearFixpoint.checked_fixedPoint accepted
  change point.length = circuit.inputs.length at width
  have pointWidth : point.length = g.actionPairs.length := width.trans (gameCircuit_inputCount g)
  have rationalInputs : point.all Rational.valid = true := by
    apply List.all_eq_true.mpr
    intro v hv
    obtain ⟨j, hj, eq⟩ := List.mem_iff_getElem.mp hv
    have raw := ((ContinuousLocalOpt.inUnit_iff _).mp (inputValid j hj)).1
    simpa only [RationalCircuit.read, List.getElem?_eq_getElem hj, Option.getD_some, eq] using raw
  have evaluated : Evaluated inputs values 0 circuit.gates :=
    circuit.evaluated point (gameCircuit_valid g valid).1 width.symm rationalInputs
  have output := gameCircuit_evaluated g inputs values evaluated
  have atInput (i a : Nat) (hi : i < g.actions.length) (ha : a < g.actionCount i) :
      p i a = inputs (g.actionWire i a) := gameCircuit_inputs_evaluated g inputs values evaluated (g.actionWire_lt hi ha)
  have atOutput (i a : Nat) (hi : i < g.actions.length) (ha : a < g.actionCount i) :
      values (circuit.outputs[g.actionWire i a]?.getD 0) = g.projectedUpdate p i a := by
    have readOut := congrArg (fun (scores : List Rat) => scores[g.actionWire i a]?.getD 0) output
    have bound : g.actionWire i a < circuit.outputs.length :=
      ((gameCircuit_square g).symm.trans (gameCircuit_inputCount g)).symm ▸ g.actionWire_lt hi ha
    have pair := g.actionPair_at hi ha
    change (circuit.outputs.map values)[g.actionWire i a]?.getD 0 =
      (g.actionPairs.map fun (j, b) => g.projectedUpdate p j b)[g.actionWire i a]?.getD 0 at readOut
    simp only [List.getElem?_map, List.getElem?_eq_getElem bound, pair, Option.map_some, Option.getD_some] at readOut
    simpa only [List.getElem?_eq_getElem bound, Option.getD_some] using readOut
  have isFixed (i : Nat) (hi : i < g.actions.length) (a : Nat) (ha : a < g.actionCount i) :
      g.projectedUpdate p i a = p i a := by
    let wire := g.actionWire i a
    have inside : wire < point.length := pointWidth.symm ▸ g.actionWire_lt hi ha
    have fixedAt := fixed wire inside
    let out := circuit.outputs[wire]?.getD 0
    have denominator : 0 < (read (circuit.evaluate point) out).denominator :=
      ((Rational.valid_iff _).mp (circuit.evaluated_read_valid point out)).1
    have inSimplex := (g.projectedUpdate_profile valid p i hi).1 a ha
    change inputs wire = (ContinuousLocalOpt.clamp (read (circuit.evaluate point) out)).toRat at fixedAt
    have position : (read (circuit.evaluate point) out).toRat = g.projectedUpdate p i a := atOutput i a hi ha
    rw [ContinuousLocalOpt.clamp_eq denominator, position, min_eq_right inSimplex.2, max_eq_right inSimplex.1] at fixedAt
    exact fixedAt.symm.trans (atInput i a hi ha).symm
  obtain ⟨mixed, supported⟩ := g.projectedUpdate_fixed valid p isFixed nonnegative
  have agree (i : Nat) (hi : i < g.actions.length) (a : Nat) (ha : a < g.actionCount i) : p i a = profile.toRat i a := by
    exact (atInput i a hi ha).trans (congrArg TFNP.Rational.toRat (recoverRows_read g point hi ha)).symm
  have recoveredMixed := g.mixedProfile_of_agrees agree mixed
  have recoveredSupport := g.wellSupported_of_agrees valid agree supported
  have allProbabilities (i : Nat) (hi : i < g.actions.length) :
      ∀ q ∈ profile.row i, Rational.probability q = true := by
    intro q hq
    have row : profile.row i = (List.range (g.actionCount i)).map (fun a => read point (g.actionWire i a)) := by
      simp only [profile, recoverRows, Profile.row, List.getElem?_map, List.getElem?_range hi,
        Option.map_some, Option.getD_some, Game.actionWire]
    rw [row] at hq
    obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hq
    have bound : g.actionWire i a < point.length := pointWidth.symm ▸ g.actionWire_lt hi (List.mem_range.mp ha)
    exact (Rational.probability_iff _).mpr ((ContinuousLocalOpt.inUnit_iff _).mp (inputValid _ bound))
  have checked := checkMixedProfile_complete g profile (recoverRows_length g point)
    (fun _ hi => recoverRows_row_length g point hi) allProbabilities recoveredMixed
  have eps := ((Rational.valid_iff _).mp (Rational.normalize_valid ε)).1
  exact (checkSupportedProfile_iff ε.normalize g profile valid eps).mpr
    ⟨checked, by simpa only [Rational.normalize_toRat] using recoveredSupport⟩

def recoverFixedPoint : Game × LinearFixpoint.Answer → Profile
  | (g, .fixedPoint point _) => recoverRows (g, point)
  | (_, .invalidInstance) => []

ptime_compile_compact recoverFixedPoint

end TFNP.Polymatrix
