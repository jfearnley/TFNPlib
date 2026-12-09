import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseChartBounds
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseNeighborhood

/-! # A short step inside the grid improves or identifies an EOPL endpoint -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine

def staircaseStepSize (side : Nat) : ℚ := 1/(10*(staircaseChartBound side+1))

theorem staircaseStepSize_pos (side : Nat) : 0 < staircaseStepSize side := by
  unfold staircaseStepSize staircaseChartBound
  positivity

theorem staircaseStepSize_le_one (side : Nat) : staircaseStepSize side ≤ 1 := by
  unfold staircaseStepSize staircaseChartBound
  apply (div_le_iff₀ (by positivity)).mpr
  have nonneg : (0 : ℚ) ≤ side := Nat.cast_nonneg _
  linarith

theorem staircaseStepSize_le_half (side : Nat) : staircaseStepSize side ≤ 1/2 := by
  unfold staircaseStepSize staircaseChartBound
  apply (div_le_iff₀ (by positivity)).mpr
  have nonneg : (0 : ℚ) ≤ side := Nat.cast_nonneg _
  linarith

private theorem staircaseStepSize_retains_gain (side : Nat) :
    1/2 ≤ 1-5*staircaseChartBound side*staircaseStepSize side := by
  let bound := staircaseChartBound side
  have nonneg : 0 ≤ bound := by dsimp only [bound,staircaseChartBound]; positivity
  have denominator : 0 < 10*(bound+1) := by positivity
  have scaled : 5*bound/(10*(bound+1)) ≤ 1/2 := by
    apply (div_le_iff₀ denominator).mpr
    linarith
  change 1/2 ≤ 1-5*bound*(1/(10*(bound+1)))
  rw [← mul_div_assoc,mul_one]
  linarith

def nearestStaircaseAddress (x : ℚ) : Nat := (⌊(x+16)/32⌋ : ℤ).toNat

theorem nearestStaircaseAddress_correct (x : ℚ) (address : Nat)
    (close : |x-32*(address : ℚ)| ≤ 5) : nearestStaircaseAddress x = address := by
  obtain ⟨left,right⟩ := abs_le.mp close
  have floor : ⌊(x+16)/32⌋ = (address : ℤ) := by
    apply Int.floor_eq_iff.mpr
    push_cast
    exact ⟨by linarith,by linarith⟩
  simp only [nearestStaircaseAddress,floor,Int.toNat_natCast]

def decodeStaircaseEndpoint (x : EndOfPotentialLine.Instance) (coordinate : ℚ) : Option Answer :=
  (readMeteredAddress x (nearestStaircaseAddress coordinate)).map fun v =>
    readIncreasingEndpoint x (vertexWires v)

theorem staircaseInterior_gain_or_endpoint (x : EndOfPotentialLine.Instance) (valid : x.valid = true)
    (ready : checkMeteredSource x = none) (side : Nat) (sidePos : 0 < side) (px py : ℚ)
    (inside : 0 ≤ px ∧ px ≤ side ∧ 0 ≤ py ∧ py ≤ side)
    (endsInside : let d := staircaseVelocity (staircasePicture x) px py
      let δ := staircaseStepSize side
      0 ≤ px+δ*d.1 ∧ px+δ*d.1 ≤ side ∧ 0 ≤ py+δ*d.2 ∧ py+δ*d.2 ≤ side) :
    let d := staircaseVelocity (staircasePicture x) px py
    let δ := staircaseStepSize side
    δ/2 ≤ staircaseHeight side (staircasePicture x) (px+δ*d.1) (py+δ*d.2) -
      staircaseHeight side (staircasePicture x) px py ∨
    ∃ answer, decodeStaircaseEndpoint x px = some answer ∧ EndOfPotentialLine.IsSolution x answer := by
  let path := staircasePicture x
  let d := staircaseVelocity path px py
  let δ := staircaseStepSize side
  let bound := staircaseChartBound side
  have δpos : 0 < δ := staircaseStepSize_pos side
  have δshort : δ ≤ 1 := staircaseStepSize_le_one side
  by_cases witness : ∃ answer, decodeStaircaseEndpoint x px = some answer ∧ EndOfPotentialLine.IsSolution x answer
  · exact Or.inr witness
  · left
    have onSegment (z v : ℚ) (z0 : 0 ≤ z) (zSide : z ≤ side)
        (end0 : 0 ≤ z+δ*v) (endSide : z+δ*v ≤ side) (t : ℚ) (t0 : 0 ≤ t) (tδ : t ≤ δ) :
        0 ≤ z+t*v ∧ z+t*v ≤ side := by
      rcases le_total 0 v with positive | negative
      · exact ⟨by linarith only [z0,mul_nonneg t0 positive],
          by linarith only [endSide,mul_le_mul_of_nonneg_right tδ positive]⟩
      · exact ⟨by linarith only [end0,mul_le_mul_of_nonpos_right tδ negative],
          by linarith only [zSide,mul_nonpos_of_nonneg_of_nonpos t0 negative]⟩
    have inBox (t : ℚ) (t0 : 0 ≤ t) (tδ : t ≤ δ) :
        0 ≤ px+t*d.1 ∧ px+t*d.1 ≤ side ∧ 0 ≤ py+t*d.2 ∧ py+t*d.2 ≤ side := by
      obtain ⟨loX,hiX⟩ := onSegment px d.1 inside.1 inside.2.1 endsInside.1 endsInside.2.1 t t0 tδ
      obtain ⟨loY,hiY⟩ := onSegment py d.2 inside.2.2.1 inside.2.2.2 endsInside.2.2.1 endsInside.2.2.2 t t0 tδ
      exact ⟨loX,hiX,loY,hiY⟩
    have onlyTemplates (i j : ℤ) (t : ℚ) (t0 : 0 ≤ t) (tδ : t ≤ δ)
        (i0 : 0 ≤ i) (j0 : 0 ≤ j) (cellX : InUnitCell i (px+t*d.1)) :
        ColorTemplate.at path i j ∈ interiorTemplates := by
      rcases staircase_neighborhood x valid ready i j i0 j0 with regular | ⟨address,v,_,read,location,accepted⟩
      · exact regular
      · exfalso
        have drift : |t*d.1| ≤ 1 := by
          have speed := (staircaseVelocity_bound path px py).1
          rw [abs_mul,abs_of_nonneg t0]
          exact ((mul_le_mul_of_nonneg_left speed t0).trans_eq (mul_one t)).trans (tδ.trans δshort)
        have left : i-2 ≤ 32*(address : ℤ) := location.1
        have right : 32*(address : ℤ) ≤ i+4 := location.2.1
        have lo : (i : ℚ)-2 ≤ 32*(address : ℚ) := by exact_mod_cast left
        have hi : 32*(address : ℚ) ≤ (i : ℚ)+4 := by exact_mod_cast right
        obtain ⟨back,forward⟩ := abs_le.mp drift
        obtain ⟨cellLo,cellHi⟩ := cellX
        have close : |px-32*(address : ℚ)| ≤ 5 :=
          abs_le.mpr ⟨by linarith only [cellLo,forward,hi],by linarith only [cellHi,back,lo]⟩
        apply witness
        refine ⟨readIncreasingEndpoint x (vertexWires v.val),?_,accepted⟩
        unfold decodeStaircaseEndpoint
        rw [nearestStaircaseAddress_correct px address close,← readWireAddress_val,read]
        rfl
    have gain := staircaseStep_shortSegment side path px py δ bound sidePos δpos.le δshort
      (by dsimp only [bound,staircaseChartBound]; positivity) inBox
      (fun i j t t0 tδ i0 iSide j0 jSide hx hy => by
        refine ⟨onlyTemplates i j t t0 tδ i0 j0 hx,?_⟩
        exact staircaseChartBounds side path i j _ _ i0 iSide j0 jSide
          (sub_nonneg.mpr hx.1) (by linarith only [hx.2])
          (sub_nonneg.mpr hy.1) (by linarith only [hy.2]))
    have retains := staircaseStepSize_retains_gain side
    exact ((show δ/2 = δ*(1/2) by ring).trans_le (mul_le_mul_of_nonneg_left retains δpos.le)).trans gain

end TFNP.MeteredSubdivision
