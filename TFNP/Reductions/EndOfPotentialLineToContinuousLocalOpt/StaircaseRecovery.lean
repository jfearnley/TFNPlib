import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseLeftBoundary

/-! # Every clipped staircase step improves or reveals a source answer -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine

theorem staircaseAdvance_in_box (side : Nat) (path : ℤ × ℤ → Bool) (px py : ℚ) :
    let dest := staircaseAdvance side path px py
    0 ≤ dest.1 ∧ dest.1 ≤ side ∧ 0 ≤ dest.2 ∧ dest.2 ≤ side := by
  have bound (v : ℚ) : 0 ≤ staircaseClip side v ∧ staircaseClip side v ≤ side :=
    ⟨le_max_left ..,max_le (Nat.cast_nonneg _) (min_le_left ..)⟩
  exact ⟨(bound _).1,(bound _).2,(bound _).1,(bound _).2⟩

theorem staircaseAdvance_gain_or_endpoint (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (px py : ℚ)
    (inside : 0 ≤ px ∧ px ≤ staircaseSide x ∧ 0 ≤ py ∧ py ≤ staircaseSide x) :
    let side := staircaseSide x
    let path := staircasePicture x
    let dest := staircaseAdvance side path px py
    staircaseStepSize side/2 ≤ staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py ∨
      ∃ answer, decodeStaircaseEndpoint x px = some answer ∧ EndOfPotentialLine.IsSolution x answer := by
  let side := staircaseSide x
  let δ := staircaseStepSize side
  let path := staircasePicture x
  let d := staircaseVelocity path px py
  let dest := staircaseAdvance side path px py
  have δ0 := (staircaseStepSize_pos side).le
  have half : δ/2 ≤ δ := by linarith
  by_cases leftClip : px+δ*d.1 < 0
  · exact Or.inl (half.trans (staircaseLeft_clipped_gain x valid ready px py inside leftClip))
  by_cases bottomClip : py+δ*d.2 < 0
  · exact Or.inl (half.trans (staircaseBottom_clipped_gain x valid ready px py inside bottomClip))
  have nearUpper (z v : ℚ) (speed : v ≤ 1) (outside : (side : ℚ) < z+δ*v) : (side : ℚ)-1 ≤ z := by
    have displacement := mul_le_mul_of_nonneg_left speed δ0
    have step := staircaseStepSize_le_one side
    linarith only [displacement,step,outside]
  have speed := staircaseVelocity_bound path px py
  by_cases rightClip : (side : ℚ) < px+δ*d.1
  · exact Or.inl (half.trans (staircaseUpperBoundary_gain x valid px py inside
      (Or.inl (nearUpper px d.1 (abs_le.mp speed.1).2 rightClip))))
  by_cases topClip : (side : ℚ) < py+δ*d.2
  · exact Or.inl (half.trans (staircaseUpperBoundary_gain x valid px py inside
      (Or.inr (nearUpper py d.2 (abs_le.mp speed.2).2 topClip))))
  have endsIn : 0 ≤ px+δ*d.1 ∧ px+δ*d.1 ≤ side ∧ 0 ≤ py+δ*d.2 ∧ py+δ*d.2 ≤ side :=
    ⟨le_of_not_gt leftClip,le_of_not_gt rightClip,le_of_not_gt bottomClip,le_of_not_gt topClip⟩
  have unclipped : dest = (px+δ*d.1,py+δ*d.2) := by
    change (max 0 (min (side : ℚ) (px+δ*d.1)),max 0 (min (side : ℚ) (py+δ*d.2))) = _
    rw [min_eq_right endsIn.2.1,max_eq_right endsIn.1,min_eq_right endsIn.2.2.2,max_eq_right endsIn.2.2.1]
  change δ/2 ≤ staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py ∨ _
  rw [unclipped]
  exact staircaseInterior_gain_or_endpoint x valid ready side (staircaseSide_pos x) px py inside endsIn

end TFNP.MeteredSubdivision
