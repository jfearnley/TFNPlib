import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleProgram
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.GradientBounds
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.StaircaseSamples

/-! # Sizes of the mesh, smoothing radius and dyadic precision -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision LinearFixpoint LinearSystem

theorem staircaseSites_card (side : Nat) : (staircaseSites side).card = side+1 := by
  simp [staircaseSites,Int.card_Icc]

theorem heightSample_abs_le (side : Nat) (path : Int × Int → Bool) (p : Int × Int)
    (site : p ∈ staircaseSites side ×ˢ staircaseSites side) :
    |heightSample side path p| ≤ 4*(side : Rat)+2 := by
  have bounds := Finset.mem_product.mp site
  have x := Finset.mem_Icc.mp bounds.1
  have y := Finset.mem_Icc.mp bounds.2
  have h := StaircaseColor.height_bound side p (staircaseColor path p) x y
  exact (abs_of_nonneg h.1).trans_le h.2

theorem smoothedHeight_abs_le (sites : Finset (Int × Int)) (height : Int × Int → Rat)
    (cap r x y : Rat) (capNonneg : 0 ≤ cap) (positive : 0 < r)
    (bounded : ∀ p ∈ sites, |height p| ≤ cap) :
    |smoothedHeight sites height r x y| ≤ (sites.card : Rat)*cap/(4*r^2) := by
  have eq : (sites.card : Rat)*cap/(4*r^2) =
      (sites.card : Rat)*(cap*(1/(2*r))*(1/(2*r))) := by ring
  rw [eq,smoothedHeight]
  apply sum_abs_le_of_term
  intro p member
  rw [abs_mul,abs_mul]
  exact mul_le_mul (mul_le_mul (bounded p member) (averagedTent_abs_le r _ positive) (abs_nonneg _) capNonneg)
    (averagedTent_abs_le r _ positive) (abs_nonneg _) (by positivity)

theorem smoothingRadiusDen_pos (side : Nat) : 0 < smoothingRadiusDen side := by
  unfold smoothingRadiusDen
  positivity

theorem smoothingHeightDen_pos (side : Nat) : 0 < smoothingHeightDen side := by
  have r := smoothingRadiusDen_pos side
  dsimp only [smoothingHeightDen]
  positivity

theorem mesaScale_side (o : MesaOracle) : o.scale.side = staircaseSide o.source :=
  staircaseBinarySide_eq o.source

theorem mesaScale_radiusDen (o : MesaOracle) : o.scale.radiusDen = smoothingRadiusDen o.scale.side := rfl

theorem mesaScale_heightDen (o : MesaOracle) : o.scale.heightDen = smoothingHeightDen o.scale.side := rfl

theorem mesaScale_intervals (o : MesaOracle) :
    o.scale.intervals = 2*2^o.addressWidth.length-1 := by simp [MesaOracle.scale,powerFor_eq]

theorem mesaScale_precision (o : MesaOracle) :
    o.scale.precision = 65536*(2^o.addressWidth.length)*(2^o.addressWidth.length) := by
  simp only [MesaOracle.scale,powerFor_eq,List.length_append,List.length_replicate,pow_add,Nat.reducePow]
  ring

theorem mesaScale_intervals_pos (o : MesaOracle) : 0 < o.scale.intervals := by
  rw [mesaScale_intervals]
  have := Nat.two_pow_pos o.addressWidth.length
  omega

theorem mesaScale_precision_pos (o : MesaOracle) : 0 < o.scale.precision := by
  rw [mesaScale_precision]
  positivity

theorem mesaScale_precision_ge (o : MesaOracle) :
    16384*o.scale.intervals^2 ≤ o.scale.precision := by
  rw [mesaScale_precision]
  have n : o.scale.intervals ≤ 2*2^o.addressWidth.length := by rw [mesaScale_intervals]; exact Nat.sub_le ..
  rw [pow_two]
  calc
    _ ≤ 16384*((2*2^o.addressWidth.length)*(2*2^o.addressWidth.length)) :=
      Nat.mul_le_mul_left _ (Nat.mul_le_mul n n)
    _ = _ := by ring

theorem mesaScale_intervals_ge (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source) :
    1024*o.scale.heightDen ≤ o.scale.intervals := by
  have h := magnitudeWidth_spec (1024*smoothingHeightDen (staircaseBinarySide o.source))
  change 1024*o.scale.heightDen < 2^(mesaAddressWidth o.source).length at h
  rw [mesaScale_intervals,width]
  omega

theorem mesaOracle_offset (o : MesaOracle) :
    o.centerOffset = 128 * (2^o.addressWidth.length) * o.scale.precision := by
  rw [MesaOracle.centerOffset,powerFor_eq,List.length_drop,mesaScale_precision]
  have n : o.coefficientWidth.length - 1 = o.addressWidth.length+o.addressWidth.length+
      o.addressWidth.length+23 := by
    simp [MesaOracle.coefficientWidth]
    omega
  rw [n,pow_add,pow_add,pow_add]
  norm_num
  ring

end TFNP.QuadraticKKT.StaircaseSmoothing
