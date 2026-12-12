import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleGrid

/-! # Mesh regularity and a strong ascent axis -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa

theorem oracle_mesh_bounds (o : MesaOracle) :
    0 < meshSize o.scale.intervals ∧ meshSize o.scale.intervals ≤ 1 := by
  have n : (1 : Rat) ≤ o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  unfold meshSize
  exact ⟨by positivity,div_le_one (by positivity) |>.mpr n⟩

theorem oracle_rounding_budget (o : MesaOracle) :
    1/(o.scale.precision : Rat) ≤ (meshSize o.scale.intervals)^2/16384 := by
  have big : (16384 : Rat)*(o.scale.intervals : Rat)^2 ≤ o.scale.precision := by
    exact_mod_cast mesaScale_precision_ge o
  have n : (0 : Rat) < o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  have eq : (meshSize o.scale.intervals)^2/16384 = 1/(16384*(o.scale.intervals : Rat)^2) := by
    unfold meshSize
    field_simp
  rw [eq]
  exact one_div_le_one_div_of_le (by positivity) big

private theorem oracle_near_displacement (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source)
    (x y : Point) (close : distanceLE x y (meshSize o.scale.intervals)) (axis : Fin 2) :
    |o.scale.span*(y axis-x axis)| ≤ o.scale.radius := by
  rw [abs_mul,abs_of_nonneg (zero_le_one.trans (mesaScale_span_bounds o).1), abs_sub_comm]
  exact (mul_le_mul_of_nonneg_left (close axis) (zero_le_one.trans (mesaScale_span_bounds o).1)).trans
    (oracle_mesh_small o width)

theorem oracle_gradient_mesh (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source)
    (x y : Point) (close : distanceLE x y (meshSize o.scale.intervals)) :
    distanceLE (o.scale.gradient (staircasePicture o.source) y)
      (o.scale.gradient (staircasePicture o.source) x) (meshSize o.scale.intervals/64) := by
  have bound := normalizedGradient_variation o.scale (staircasePicture o.source)
    (mesaScale_radius_small o).1 (smoothingHeightDen_pos o.scale.side)
    (zero_le_one.trans (mesaScale_span_bounds o).1) x y
    (oracle_near_displacement o width x y close 0) (oracle_near_displacement o width x y close 1)
  have upper := mul_le_mul_of_nonneg_right (oracle_variation_small o)
    (add_nonneg (abs_nonneg (y 0-x 0)) (abs_nonneg (y 1-x 1)))
  intro axis
  have component := bound axis
  change |o.scale.gradient (staircasePicture o.source) y axis-
    o.scale.gradient (staircasePicture o.source) x axis| ≤ _ at component
  rw [abs_sub_comm (y 0) (x 0),abs_sub_comm (y 1) (x 1)] at upper component
  linarith only [component,upper,close 0,close 1]

theorem oracle_taylor_mesh (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source)
    (x y : Point) (close : distanceLE x y (meshSize o.scale.intervals)) :
    |o.scale.height (staircasePicture o.source) y-o.scale.height (staircasePicture o.source) x-
      dot (o.scale.gradient (staircasePicture o.source) x) (fun axis => y axis-x axis)| ≤
      (meshSize o.scale.intervals)^2/64 := by
  have bound := normalizedHeight_taylor o.scale (staircasePicture o.source) (mesaScale_radius_small o).1
    (smoothingHeightDen_pos o.scale.side) x y (oracle_near_displacement o width x y close 0)
    (oracle_near_displacement o width x y close 1)
  have upper := mul_le_mul_of_nonneg_right (oracle_variation_small o)
    (add_nonneg (sq_nonneg (y 0-x 0)) (sq_nonneg (y 1-x 1)))
  have component (axis : Fin 2) : (y axis-x axis)^2 ≤ (meshSize o.scale.intervals)^2 := by
    rw [← sq_abs]
    apply pow_le_pow_left₀ (abs_nonneg _)
    rw [abs_sub_comm]
    exact close axis
  linarith only [bound,upper,component 0,component 1]

theorem gridSample_gradient_small (o : MesaOracle) (i : GridAddress o.scale.intervals) (axis : Fin 2) :
    |(o.gridSample i).gradient axis| ≤ 1/100 := by
  let g := o.scale.gradient (staircasePicture o.source) (gridPoint i)
  have drift := (gridSample_error o i).1 axis
  change |(o.gridSample i).gradient axis-g axis/2| ≤ _ at drift
  have bounded : |g axis/2| ≤ 1/4096 := by
    rw [abs_div,abs_of_pos (by norm_num : (0 : Rat) < 2)]
    linarith only [oracle_gradient_small o (gridPoint i) axis]
  have triangle := abs_add_le ((o.gridSample i).gradient axis-g axis/2) (g axis/2)
  rw [sub_add_cancel] at triangle
  have meshSq : (meshSize o.scale.intervals)^2 ≤ 1 := by
    have h := oracle_mesh_bounds o
    exact (pow_le_pow_left₀ h.1.le h.2 2).trans_eq (one_pow _)
  linarith only [triangle,bounded,drift,oracle_rounding_budget o,meshSq]

theorem oracle_grid_regular {ι : Type} [Fintype ι] [Nonempty ι]
    (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source)
    (intercept : GridAddress o.scale.intervals → ι → Face → Rat)
    (accuracy : ∀ i j face, |intercept i j face-o.scale.height (staircasePicture o.source) (gridPoint i)| ≤
      (meshSize o.scale.intervals)^2/8) :
    (sampleVariantGrid o.scale.intervals (fun i => (o.gridSample i).gradient) intercept).Regular
      (meshSize o.scale.intervals) := by
  let mesh := meshSize o.scale.intervals
  have bounds := oracle_mesh_bounds o
  have sqLe : mesh^2 ≤ mesh := by
    have h := mul_le_mul_of_nonneg_right bounds.2 bounds.1.le
    nlinarith only [h]
  have rounded (i : GridAddress o.scale.intervals) (axis : Fin 2) :
      |(o.gridSample i).gradient axis-o.scale.gradient (staircasePicture o.source) (gridPoint i) axis/2| ≤ mesh/8 := by
    have e := (gridSample_error o i).1 axis
    change |(o.gridSample i).gradient axis-o.scale.gradient (staircasePicture o.source) (gridPoint i) axis/2| ≤ _ at e
    have budget : 1/(o.scale.precision : Rat) ≤ mesh^2/16384 := oracle_rounding_budget o
    linarith only [e,budget,sqLe,bounds.1]
  refine sampleVariantGrid_regular _ (mesaScale_intervals_pos o)
    (o.scale.height (staircasePicture o.source)) (o.scale.gradient (staircasePicture o.source)) _ _
    (gridSample_gradient_small o) ?_ rounded accuracy ?_ ?_
  · intro i j face
    have center := abs_le.mp (oracle_height_small o (gridPoint i))
    have err := abs_le.mp (accuracy i j face)
    have nTwo : (2 : Rat) ≤ o.scale.intervals := by
      have h : 0 < o.scale.heightDen := smoothingHeightDen_pos o.scale.side
      have n := mesaScale_intervals_ge o width
      exact_mod_cast (show 2 ≤ o.scale.intervals by omega)
    have half : mesh ≤ 1/2 := by
      change 1/(o.scale.intervals : Rat) ≤ 1/2
      exact one_div_le_one_div_of_le (by norm_num) nTwo
    change (meshSize o.scale.intervals)^2 ≤ meshSize o.scale.intervals at sqLe
    change meshSize o.scale.intervals ≤ 1/2 at half
    constructor <;> linarith only [center.1,center.2,err.1,err.2,sqLe,half]
  · intro i j close axis
    have drift := oracle_gradient_mesh o width (gridPoint i) (gridPoint j) close axis
    linarith only [drift,bounds.1]
  · intro i j close
    have err := oracle_taylor_mesh o width (gridPoint i) (gridPoint j) close
    linarith only [err,sq_nonneg mesh]

private theorem oracle_threshold_large (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source) :
    256*meshSize o.scale.intervals ≤ 1/(4*(o.scale.heightDen : Rat)) := by
  have hPos : (0 : Rat) < o.scale.heightDen := by exact_mod_cast smoothingHeightDen_pos o.scale.side
  have nPos : (0 : Rat) < o.scale.intervals := by exact_mod_cast mesaScale_intervals_pos o
  have big : (1024 : Rat)*o.scale.heightDen ≤ o.scale.intervals := by exact_mod_cast mesaScale_intervals_ge o width
  unfold meshSize
  rw [mul_one_div]
  apply (div_le_div_iff₀ nPos (by positivity)).mpr
  linarith only [big]

theorem oracle_grid_ascent (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source)
    (p : Point) (inside : InBox p) (valid : o.source.valid = true) (ready : checkMeteredSource o.source = none)
    (noAnswer : ¬∃ answer, decodeStaircaseEndpoint o.source (o.scale.inset p).1 = some answer ∧
      EndOfPotentialLine.IsSolution o.source answer) :
    ∃ (axis : Fin 2) (positive : Bool) (i : GridAddress o.scale.intervals),
      (if positive then p axis < 1 else 0 < p axis) ∧
      distanceLE p (gridPoint i) (meshSize o.scale.intervals/2) ∧
      11*meshSize o.scale.intervals ≤ oriented positive ((o.gridSample i).gradient axis) := by
  let mesh := meshSize o.scale.intervals
  let threshold := 1/(4*(o.scale.heightDen : Rat))
  let g := o.scale.gradient (staircasePicture o.source)
  obtain ⟨i,close⟩ := gridPoint_exists_near (mesaScale_intervals_pos o) p inside
  have bounds : 0 < mesh ∧ mesh ≤ 1 := oracle_mesh_bounds o
  have nearest : distanceLE p (gridPoint i) mesh := fun axis => (close axis).trans (by linarith only [bounds.1])
  have drift := oracle_gradient_mesh o width p (gridPoint i) nearest
  have high : 256*mesh ≤ threshold := oracle_threshold_large o width
  have rounding : 1/(o.scale.precision : Rat) ≤ mesh/8 := by
    have sqLe : mesh^2 ≤ mesh := by
      have t := mul_le_mul_of_nonneg_right bounds.2 bounds.1.le
      nlinarith only [t]
    linarith only [oracle_rounding_budget o,sqLe,bounds.1]
  have lifts (axis : Fin 2) (positive : Bool) (gain : threshold ≤ oriented positive (g p axis)) :
      11*mesh ≤ oriented positive ((o.gridSample i).gradient axis) := by
    have variation := abs_le.mp (drift axis)
    have err := abs_le.mp (((gridSample_error o i).1 axis).trans rounding)
    have meshPos := bounds.1
    dsimp only [mesh,g] at gain high err meshPos ⊢
    cases positive <;> simp only [oriented, Bool.false_eq_true, ↓reduceIte] at gain ⊢ <;>
      linarith only [gain,high,variation.1,variation.2,err.1,err.2,meshPos]
  rcases oracle_feasible_axis o p inside valid ready noAnswer with hx | hx | hy | hy
  · exact ⟨0,true,i,hx.2,close,lifts 0 true hx.1⟩
  · exact ⟨0,false,i,hx.2,close,lifts 0 false hx.1⟩
  · exact ⟨1,true,i,hy.2,close,lifts 1 true hy.1⟩
  · exact ⟨1,false,i,hy.2,close,lifts 1 false hy.1⟩

end TFNP.QuadraticKKT.StaircaseSmoothing
