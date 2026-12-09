import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.AnswerRecovery
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitEvaluation
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitWeights

/-! # The generated arithmetic circuits satisfy the continuous verifier's model -/

namespace TFNP.MeteredSubdivision

open RationalCircuit ContinuousLocalOpt

private theorem portValidity (p : RationalPoint) (cube : p.inCube = true) : p.coordinates.all Rational.valid = true := by
  simp only [RationalPoint.inCube,Bool.and_eq_true_iff,inUnit_iff] at cube
  simp [RationalPoint.coordinates,cube.1.1.1,cube.1.2.1,cube.2.1]

private theorem clampedOutput (c : Circuit) (p : RationalPoint) (i : Nat) :
    (onOutput c (c.evaluate p.coordinates) i).toRat =
      max 0 (min 1 (read (c.evaluate p.coordinates) (c.outputs[i]?.getD 0)).toRat) := by
  let j := c.outputs[i]?.getD 0
  have pos := ((Rational.valid_iff _).mp (c.evaluated_read_valid p.coordinates j)).1
  exact clamp_eq pos

private theorem clipScale (side : Nat) (positive : 0 < side) (r : ℚ) :
    max 0 (min 1 (r/(side : ℚ))) = staircaseClip side r/side := by
  have pos : (0 : ℚ) < side := by exact_mod_cast positive
  unfold staircaseClip
  by_cases low : r ≤ 0
  · have divLow : r/(side : ℚ) ≤ 0 := div_nonpos_of_nonpos_of_nonneg low pos.le
    rw [min_eq_right (divLow.trans zero_le_one),max_eq_left divLow,
      min_eq_right (low.trans pos.le),max_eq_left low,zero_div]
  · have hi : 0 ≤ r := le_of_not_ge low
    by_cases middle : r ≤ side
    · rw [min_eq_right ((div_le_one pos).mpr middle),max_eq_right (div_nonneg hi pos.le),
        min_eq_right middle,max_eq_right hi]
    · have high : (side : ℚ) ≤ r := le_of_not_ge middle
      rw [min_eq_left ((one_le_div pos).mpr high),max_eq_right zero_le_one,min_eq_left high,
        max_eq_right pos.le,div_self pos.ne']

theorem staircaseInstance_realizes (x : EndOfPotentialLine.Instance) (c : BooleanCircuit)
    (lookup : StencilLookup x c) : RealizesStaircase x (staircaseInstanceFromProbe (x,c)) := by
  let target := staircaseInstanceFromProbe (x,c)
  let width := staircaseProbeWidth x
  let cuts := probeCuts width
  let side := staircaseSide x
  let colors := BooleanArithmetic.arithmeticCircuit c
  let pot := staircasePotentialCircuit side cuts colors
  let up := staircaseUpdateCircuit side cuts colors
  have pos := staircaseSide_pos x
  have sideEq : staircaseBinarySide x = side := staircaseBinarySide_eq x
  have cutsEq : staircaseProbeCutsFor (staircaseCircuitWidths x) = cuts := by
    rw [staircaseProbeCutsFor_eq,staircaseCircuitWidths_length]
  have potentialEq : target.data.potential = pot := by
    unfold target staircaseInstanceFromProbe staircaseInstanceDataFromProbe
    dsimp only
    rw [sideEq,cutsEq]
  have updateEq : target.data.update = up := by
    unfold target staircaseInstanceFromProbe staircaseInstanceDataFromProbe
    dsimp only
    rw [sideEq,cutsEq]
  have colorValid := BooleanArithmetic.arithmeticCircuit_valid c lookup.valid
  have colorWidth : colors.inputs.length = 2*cuts.length := by
    dsimp only [cuts]
    rw [probeCuts_length]
    exact lookup.inputWidth
  have limits : (staircaseHeightCap side : ℚ) = staircaseHeightLimit side := by
    unfold staircaseHeightCap staircaseHeightLimit
    push_cast
    rfl
  have step : (staircaseStepDenominator side : ℚ) = 10*(staircaseChartBound side+1) := by
    unfold staircaseStepDenominator staircaseChartBound
    push_cast
    ring
  refine ⟨staircaseInstanceFromProbe_valid x c lookup.valid lookup.inputWidth,?_,?_,?_,?_⟩
  · change (⟨1,4*staircaseStepDenominator (staircaseBinarySide x)*
      staircaseHeightCap (staircaseBinarySide x)⟩ : Rational).toRat = staircaseTolerance side
    rw [sideEq,Rational.toRat_eq_div]
    simp only [Nat.cast_mul,Int.cast_one,Nat.cast_ofNat,limits,step,staircaseTolerance,staircaseStepSize]
    have heightPos : 0 < staircaseHeightLimit side := by unfold staircaseHeightLimit; positivity
    have chartPos : 0 < staircaseChartBound side + 1 := by unfold staircaseChartBound; positivity
    field_simp [heightPos.ne',chartPos.ne']
  · change (⟨8*((staircaseBinarySide x : ℤ)+1),1⟩ : Rational).toRat = staircaseLipschitz side
    rw [sideEq,Rational.toRat_eq_div]
    simp only [Int.cast_mul,Int.cast_add,Int.cast_ofNat,Int.cast_natCast,Int.cast_one,Nat.cast_one,div_one,staircaseLipschitz]
  · intro p cube
    have certified := staircasePotentialCircuit_valid side cuts colors pos colorValid colorWidth
    have trace := pot.evaluated p.coordinates certified rfl (portValidity p cube)
    have result := staircasePotentialCircuit_evaluated x c lookup p.toPoint (RationalPoint.inCube_sound cube) _ _
      (by rfl) (by rfl) trace
    change (onOutput target.data.potential (target.data.potential.evaluate p.coordinates) 0).toRat = _
    rw [potentialEq,clampedOutput,result]
    obtain ⟨u0,u1⟩ := normalizedStaircasePotential_unit x p.toPoint (RationalPoint.inCube_sound cube)
    rw [min_eq_right u1,max_eq_right u0]
  · intro p cube
    have certified := staircaseUpdateCircuit_valid side cuts colors pos colorValid colorWidth
    have trace := up.evaluated p.coordinates certified rfl (portValidity p cube)
    obtain ⟨fieldX,fieldY,fieldZ⟩ := staircaseUpdateCircuit_evaluated x c lookup p.toPoint
      (RationalPoint.inCube_sound cube) _ _ (by rfl) (by rfl) (by rfl) trace
    funext i
    have u := RationalPoint.inCube_sound cube i
    unfold updateValue InstanceData.updateAt RationalPoint.toPoint normalizedStaircaseUpdate
    rw [updateEq]
    dsimp only
    by_cases ix : i.val = 0
    · simp only [ix,↓reduceIte]
      rw [clampedOutput,fieldX,clipScale side pos]
      rfl
    · by_cases iy : i.val = 1
      · simp only [iy,show (1 : Nat) ≠ 0 by decide,↓reduceIte]
        rw [clampedOutput,fieldY,clipScale side pos]
        rfl
      · have iz : i = 2 := Fin.ext (by have := i.isLt; omega)
        subst i
        change (onOutput up (up.evaluate p.coordinates) 2).toRat = p.toPoint 2
        rw [clampedOutput,fieldZ,min_eq_right u.2,max_eq_right u.1]

end TFNP.MeteredSubdivision
