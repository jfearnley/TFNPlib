import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ParityProbes
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleGridEstimates
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddresses

/-! # Exact fixed-width encodings of the mesa planes -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa LinearFixpoint

theorem gridAddress_length (width index : Nat) : (gridAddress width index).length = width := by
  induction width generalizing index with
  | zero => rfl
  | succ width ih =>
    by_cases top : 2^width ≤ index <;> simp only [gridAddress,top,↓reduceIte,List.length_cons,ih]

theorem mesaOracle_gridAddress (o : MesaOracle) (x y : Nat)
    (xFits : x < 2^o.addressWidth.length) (yFits : y < 2^o.addressWidth.length) :
    o.gridAddress (gridAddress o.addressWidth.length x ++ gridAddress o.addressWidth.length y) =
      (2*x+parityBit o.xOdd,2*y+parityBit o.yOdd) := by
  unfold MesaOracle.gridAddress
  rw [List.take_left' (gridAddress_length _ _),List.drop_left' (gridAddress_length _ _)]
  change (2*fromProbeBits (gridAddress o.addressWidth.length x)+parityBit o.xOdd,
    2*fromProbeBits (gridAddress o.addressWidth.length y)+parityBit o.yOdd) = _
  rw [fromProbeBits_address _ _ xFits,fromProbeBits_address _ _ yFits]

private theorem gridCenter_bound (o : MesaOracle) (i : GridAddress o.scale.intervals) :
    let center := o.gridCenter (i 0).val (i 1).val
    |center.1| ≤ (o.scale.precision : Int) ∧
      |center.2.1| ≤ (o.scale.precision : Int) ∧ |center.2.2| ≤ (o.scale.precision : Int) := by
  let s := o.scale
  let p := gridPoint i
  let center := o.gridCenter (i 0).val (i 1).val
  let sample := o.gridSample i
  have precise : (0 : Rat) < s.precision := by exact_mod_cast mesaScale_precision_pos o
  have slope (axis : Fin 2) : |sample.gradient axis| ≤ 1/100 := gridSample_gradient_small o i axis
  have dotBound : |dot sample.gradient p| ≤ 2*(1/100)*1 := by
    have inBox := gridPoint_in_box (mesaScale_intervals_pos o) i
    exact dot_abs_le _ _ _ _ slope (fun axis => by
      rw [abs_of_nonneg (inBox axis).1]
      exact (inBox axis).2)
  have intercept := (gridSample_error o i).2 Face.center
  change |sample.intercept Face.center-s.height (staircasePicture o.source) p| ≤ _ at intercept
  have size := oracle_height_small o p
  have budget := oracle_rounding_budget o
  have meshSq : (meshSize s.intervals)^2 ≤ 1 := by
    have b := oracle_mesh_bounds o
    exact (pow_le_pow_left₀ b.1.le b.2 2).trans_eq (one_pow _)
  have constEq : sample.intercept Face.center = (center.1 : Rat)/(s.precision : Rat)+dot sample.gradient p := by
    change _ = (center.1 : Rat)/(s.precision : Rat)+dot sample.gradient (gridPoint i)
    rw [← gridSample_location o i]
    rfl
  have small : |(center.1 : Rat)/(s.precision : Rat)| ≤ 1 := by
    rw [constEq] at intercept
    exact abs_le.mpr ⟨
      by linarith only [(abs_le.mp dotBound).2,(abs_le.mp size).1,(abs_le.mp intercept).1,budget,meshSq],
      by linarith only [(abs_le.mp dotBound).1,(abs_le.mp size).2,(abs_le.mp intercept).2,budget,meshSq]⟩
  have bound (z : Int) (h : |(z : Rat)/(s.precision : Rat)| ≤ 1) : |z| ≤ (s.precision : Int) := by
    rw [abs_div,abs_of_pos precise,div_le_one precise] at h
    exact_mod_cast h
  exact ⟨bound _ small,bound _ ((slope 0).trans (by norm_num)),bound _ ((slope 1).trans (by norm_num))⟩

private theorem planes_bound (s : MesaScale) (center : Int × Int × Int) (ix iy : Nat)
    (wPos : 0 < s.precision) (xn : ix ≤ s.intervals) (yn : iy ≤ s.intervals)
    (ba : |center.1| ≤ (s.precision : Int)) (bx : |center.2.1| ≤ (s.precision : Int))
    (by' : |center.2.2| ≤ (s.precision : Int)) :
    ∀ z ∈ s.planes center ix iy, |z| ≤ (7+12*(s.intervals : Int))*(s.precision : Int) := by
  let n := (s.intervals : Int)
  let w := (s.precision : Int)
  let x := (ix : Int)
  let y := (iy : Int)
  let a := center.1
  let gx := center.2.1
  let gy := center.2.2
  have wPos' : 0 < w := by dsimp only [w]; exact_mod_cast wPos
  have n0 : 0 ≤ n := Int.natCast_nonneg _
  have upperX : x ≤ n := by dsimp only [x,n]; exact_mod_cast xn
  have upperY : y ≤ n := by dsimp only [y,n]; exact_mod_cast yn
  have x0 : 0 ≤ x := Int.natCast_nonneg _
  have y0 : 0 ≤ y := Int.natCast_nonneg _
  have wallPlus (j : Int) (lo : 0 ≤ j) (hi : j ≤ n) : |(6+12*j)*w| ≤ (6+12*n)*w := by
    rw [abs_mul,abs_of_pos wPos',abs_of_nonneg (by omega : 0 ≤ 6+12*j)]
    exact mul_le_mul_of_nonneg_right (by omega) wPos'.le
  have wallMinus (j : Int) (lo : 0 ≤ j) (hi : j ≤ n) : |(6-12*j)*w| ≤ (6+12*n)*w := by
    rw [abs_mul,abs_of_pos wPos']
    exact mul_le_mul_of_nonneg_right (abs_le.mpr ⟨by omega,by omega⟩) wPos'.le
  have base (z : Int) (small : |z| ≤ w) : |z| ≤ (7+12*n)*w :=
    small.trans (by nlinarith only [wPos',mul_nonneg n0 wPos'.le])
  have addWall (z t : Int) (small : |z| ≤ w) (offset : |t| ≤ (6+12*n)*w) :
      |z+t| ≤ (7+12*n)*w := by
    have h := abs_add_le z t
    nlinarith only [h,small,offset]
  have wallSlope : |12*n*w| ≤ (6+12*n)*w := by
    rw [abs_of_nonneg (by positivity)]
    nlinarith only [wPos']
  have subSlope : |-(12*n*w)| ≤ (6+12*n)*w := by rw [abs_neg]; exact wallSlope
  intro z member
  change z ∈ [a,gx,gy,a+(6+12*x)*w,gx-12*n*w,gy,
    a+(6-12*x)*w,gx+12*n*w,gy,a+(6+12*y)*w,gx,gy-12*n*w,
    a+(6-12*y)*w,gx,gy+12*n*w] at member
  simp only [List.mem_cons,List.not_mem_nil,or_false] at member
  rcases member with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact base a ba
  · exact base gx bx
  · exact base gy by'
  · exact addWall a _ ba (wallPlus x x0 upperX)
  · exact addWall gx _ bx subSlope
  · exact base gy by'
  · exact addWall a _ ba (wallMinus x x0 upperX)
  · exact addWall gx _ bx wallSlope
  · exact base gy by'
  · exact addWall a _ ba (wallPlus y y0 upperY)
  · exact base gx bx
  · exact addWall gy _ by' subSlope
  · exact addWall a _ ba (wallMinus y y0 upperY)
  · exact base gx bx
  · exact addWall gy _ by' wallSlope

theorem mesaPlanes_numerator_abs_le (o : MesaOracle) (i : GridAddress o.scale.intervals) (z : Int)
    (member : z ∈ o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val) :
    |z| ≤ (7+12*(o.scale.intervals : Int))*(o.scale.precision : Int) := by
  have ⟨ba,bx,by'⟩ := gridCenter_bound o i
  exact planes_bound o.scale _ _ _ (mesaScale_precision_pos o) (Nat.le_of_lt_succ (i 0).isLt)
    (Nat.le_of_lt_succ (i 1).isLt) ba bx by' z member

theorem mesaPlanes_numerator_bound (o : MesaOracle) (i : GridAddress o.scale.intervals) :
    let s := o.scale
    let center := o.gridCenter (i 0).val (i 1).val
    ∀ z ∈ s.planes center (i 0).val (i 1).val, |z| < (o.centerOffset : Int) := by
  change ∀ z ∈ o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val, |z| < (o.centerOffset : Int)
  intro z member
  have wPos : (0 : Int) < o.scale.precision := by exact_mod_cast mesaScale_precision_pos o
  apply (mesaPlanes_numerator_abs_le o i z member).trans_lt
  rw [mesaOracle_offset]
  have countPos : 0 < (2 : Nat)^o.addressWidth.length := Nat.two_pow_pos _
  have intervals := mesaScale_intervals o
  have bound : 7+12*(o.scale.intervals : Int) < 128*((2^o.addressWidth.length : Nat) : Int) := by
    have h : (o.scale.intervals : Int) ≤ 2*((2^o.addressWidth.length : Nat) : Int) := by
      exact_mod_cast (intervals.trans_le (Nat.sub_le ..))
    have pos : (0 : Int) < ((2^o.addressWidth.length : Nat) : Int) := by exact_mod_cast countPos
    omega
  push_cast
  exact mul_lt_mul_of_pos_right bound wPos

theorem mesaOracle_capacity (o : MesaOracle) :
    (2 : Nat)^o.coefficientWidth.length = 2*o.centerOffset := by
  rw [MesaOracle.centerOffset,powerFor_eq,List.length_drop]
  have positive : 0 < o.coefficientWidth.length := by simp [MesaOracle.coefficientWidth]
  conv => lhs; rw [show o.coefficientWidth.length = o.coefficientWidth.length-1+1 by omega,pow_succ,Nat.mul_comm]

theorem mesaPlanes_encode_decode (o : MesaOracle) (i : GridAddress o.scale.intervals) :
    let s := o.scale
    let planes := s.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    let values := planes.map fun a => (a+(o.centerOffset : Int)).toNat
    GridCoordinates.decode o.coefficientWidth.length values.length (GridCoordinates.encode o.coefficientWidth values) = values ∧
      values.map (fun a : Nat => (a : Int)-(o.centerOffset : Int)) = planes := by
  let planes := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
  let values := planes.map fun a => (a+(o.centerOffset : Int)).toNat
  change GridCoordinates.decode o.coefficientWidth.length values.length (GridCoordinates.encode o.coefficientWidth values) = values ∧
    values.map (fun a : Nat => (a : Int)-(o.centerOffset : Int)) = planes
  constructor
  · apply GridCoordinates.decode_encode
    intro k mem
    obtain ⟨z,present,rfl⟩ := List.mem_map.mp mem
    have ⟨lower,upper⟩ := abs_lt.mp (mesaPlanes_numerator_bound o i z present)
    rw [mesaOracle_capacity]
    have target : (z+(o.centerOffset : Int)).toNat < 2*o.centerOffset := by omega
    exact target
  · dsimp only [values]
    rw [List.map_map,← List.map_id planes]
    apply List.map_congr_left
    intro z member
    have lower := (abs_lt.mp (mesaPlanes_numerator_bound o i z member)).1
    dsimp only [Function.comp_def,id]
    rw [Int.toNat_of_nonneg (by omega : 0 ≤ z+(o.centerOffset : Int))]
    omega

end TFNP.QuadraticKKT.StaircaseSmoothing
