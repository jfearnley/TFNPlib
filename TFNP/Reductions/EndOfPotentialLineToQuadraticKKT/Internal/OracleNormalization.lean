import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.NormalizedEstimates

/-! # Bounds for the chosen normalization -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa

theorem mesaScale_side_large (o : MesaOracle) : 16 ≤ o.scale.side := by
  rw [mesaScale_side,staircaseSide]
  omega

theorem mesaScale_radiusDen_value (o : MesaOracle) :
    (o.scale.radiusDen : Rat) = 128*(4*(o.scale.side : Rat)+3) := by
  rw [mesaScale_radiusDen,smoothingRadiusDen]
  push_cast
  rfl

theorem mesaScale_heightDen_value (o : MesaOracle) :
    (o.scale.heightDen : Rat) =
      1024*((o.scale.side : Rat)+1)^4*(4*(o.scale.side : Rat)+2)*(o.scale.radiusDen : Rat)^2 := by
  rw [mesaScale_heightDen]
  simp only [smoothingHeightDen,mesaScale_radiusDen,Nat.cast_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

theorem mesaScale_radius_small (o : MesaOracle) :
    0 < o.scale.radius ∧ o.scale.radius ≤ 1/8 ∧
      8*o.scale.radius*staircaseChartBound o.scale.side ≤ 1/2 := by
  let s := o.scale
  have rPos : (0 : Rat) < s.radiusDen := by exact_mod_cast smoothingRadiusDen_pos s.side
  have s0 : (0 : Rat) ≤ s.side := Nat.cast_nonneg _
  have rValue := mesaScale_radiusDen_value o
  change 0 < s.radius ∧ s.radius ≤ 1/8 ∧ 8*s.radius*staircaseChartBound s.side ≤ 1/2
  unfold MesaScale.radius
  refine ⟨div_pos one_pos rPos,?_ ,?_⟩
  · apply (div_le_iff₀ rPos).mpr
    linarith only [rValue,s0]
  · rw [mul_one_div,div_mul_eq_mul_div]
    apply (div_le_iff₀ rPos).mpr
    unfold staircaseChartBound
    linarith only [rValue,s0]

theorem mesaScale_span_bounds (o : MesaOracle) :
    1 ≤ o.scale.span ∧ o.scale.span ≤ o.scale.side := by
  have large : (16 : Rat) ≤ o.scale.side := by exact_mod_cast mesaScale_side_large o
  obtain ⟨pos,small,_⟩ := mesaScale_radius_small o
  unfold MesaScale.span
  exact ⟨by linarith only [large,small],by linarith only [pos]⟩

private theorem smoothingSize_core (o : MesaOracle) :
    let s := o.scale
    let length := (s.side : Rat)+1
    let cap := 4*(s.side : Rat)+2
    1 ≤ length ∧ 0 < cap ∧ (1 : Rat) ≤ s.radiusDen ∧ (0 : Rat) < s.heightDen := by
  have r : 0 < o.scale.radiusDen := smoothingRadiusDen_pos o.scale.side
  have h : 0 < o.scale.heightDen := smoothingHeightDen_pos o.scale.side
  have rn : (1 : Rat) ≤ o.scale.radiusDen := by exact_mod_cast r
  have hn : (0 : Rat) < o.scale.heightDen := by exact_mod_cast h
  dsimp only
  exact ⟨by have := Nat.cast_nonneg (α := Rat) o.scale.side; linarith,by positivity,rn,hn⟩

theorem oracle_mesh_small (o : MesaOracle) (width : o.addressWidth = mesaAddressWidth o.source) :
    o.scale.span*meshSize o.scale.intervals ≤ o.scale.radius := by
  let s := o.scale
  obtain ⟨len,cap,rOne,hPos⟩ := smoothingSize_core o
  have span := (mesaScale_span_bounds o).2
  have intervals : 0 < (s.intervals : Rat) := by exact_mod_cast mesaScale_intervals_pos o
  have nLarge : 1024*(s.heightDen : Rat) ≤ s.intervals := by exact_mod_cast mesaScale_intervals_ge o width
  have major : (s.side : Rat)*(s.radiusDen : Rat) ≤ s.heightDen := by
    rw [mesaScale_heightDen_value]
    have lenSq' : (1 : Rat) ≤ ((s.side : Rat)+1)^2 := by
      nlinarith only [sq_nonneg (s.side : Rat),Nat.cast_nonneg (α := Rat) s.side]
    have lenFourth : ((s.side : Rat)+1)^2 ≤ ((s.side : Rat)+1)^4 := by
      have t := mul_le_mul_of_nonneg_left lenSq' (sq_nonneg ((s.side : Rat)+1))
      nlinarith only [t]
    have sideBound : (s.side : Rat) ≤ ((s.side : Rat)+1)^2 := by nlinarith only [sq_nonneg (s.side : Rat)]
    have rr : (s.radiusDen : Rat) ≤ (s.radiusDen : Rat)^2 := by
      have t := mul_le_mul_of_nonneg_left rOne (Nat.cast_nonneg (α := Rat) s.radiusDen)
      nlinarith only [t]
    have b : (1 : Rat) ≤ 1024*(4*(s.side : Rat)+2) := by
      have := Nat.cast_nonneg (α := Rat) s.side
      linarith
    have result := mul_le_mul (sideBound.trans lenFourth) rr (Nat.cast_nonneg _) (by positivity)
    have factor := mul_le_mul_of_nonneg_right b (by positivity :
      0 ≤ ((s.side : Rat)+1)^4*(s.radiusDen : Rat)^2)
    nlinarith only [result,factor]
  change s.span*meshSize s.intervals ≤ s.radius
  unfold meshSize MesaScale.radius
  rw [mul_one_div]
  apply (div_le_div_iff₀ intervals (by positivity : (0 : Rat) < s.radiusDen)).mpr
  have scaled := mul_le_mul_of_nonneg_right span (Nat.cast_nonneg (α := Rat) s.radiusDen)
  linarith only [scaled,major,nLarge,hPos]

theorem oracle_variation_small (o : MesaOracle) : o.scale.variationBound ≤ 1/128 := by
  let s := o.scale
  let len := (s.side : Rat)+1
  let cap := 4*(s.side : Rat)+2
  let R := (s.radiusDen : Rat)
  obtain ⟨lenOne,capPos,rOne,hPos⟩ := smoothingSize_core o
  obtain ⟨spanPos,spanUpper⟩ := mesaScale_span_bounds o
  have radiusTerm : 1/(2*s.radius^2)+2 ≤ 3*R^2 := by
    have rPos : 0 < R := by dsimp only [R]; linarith only [rOne]
    have square : 1 ≤ R^2 := by have h := mul_le_mul rOne rOne zero_le_one rPos.le; nlinarith only [h]
    change 1/(2*(1/R)^2)+2 ≤ 3*R^2
    have eq : 1/(2*(1/R)^2) = R^2/2 := by field_simp
    rw [eq]
    linarith only [square]
  have spanSq : s.span^2 ≤ len^2 := by
    have cap : s.span ≤ len := spanUpper.trans (by dsimp only [len]; linarith)
    exact pow_le_pow_left₀ (by linarith only [spanPos]) cap 2
  have eq : (s.heightDen : Rat) = 1024*len^4*cap*R^2 := mesaScale_heightDen_value o
  unfold MesaScale.variationBound
  apply (div_le_iff₀ hPos).mpr
  have term0 : 0 ≤ 1/(2*s.radius^2)+2 := by positivity
  have cap0 : 0 ≤ cap := capPos.le
  have h := mul_le_mul radiusTerm spanSq (sq_nonneg s.span) (by positivity)
  have j := mul_le_mul_of_nonneg_left h (mul_nonneg (sq_nonneg len) cap0)
  change len^2*cap*(1/(2*s.radius^2)+2)*s.span^2 ≤ (1/128)*(s.heightDen : Rat)
  rw [eq]
  nlinarith only [j,show 0 ≤ len^4*cap*R^2 by positivity]

theorem oracle_height_small (o : MesaOracle) (p : Point) :
    |o.scale.height (staircasePicture o.source) p-1/2| ≤ 1/4096 := by
  let s := o.scale
  let len := (s.side : Rat)+1
  let cap := 4*(s.side : Rat)+2
  let R := (s.radiusDen : Rat)
  obtain ⟨lenOne,capPos,rOne,hPos⟩ := smoothingSize_core o
  have rPos : 0 < R := by dsimp only [R]; linarith only [rOne]
  let sites := staircaseSites s.side ×ˢ staircaseSites s.side
  let q := s.inset p
  let h := smoothedHeight sites (heightSample s.side (staircasePicture o.source)) s.radius q.1 q.2
  have bound := smoothedHeight_abs_le sites (heightSample s.side (staircasePicture o.source)) cap
    s.radius q.1 q.2 capPos.le (mesaScale_radius_small o).1
    (heightSample_abs_le s.side (staircasePicture o.source))
  have size : (sites.card : Rat) = len^2 := by
    simp only [sites,Finset.card_product,staircaseSites_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,len,pow_two]
  rw [size] at bound
  have scale : len^2*cap/(4*s.radius^2) = len^2*cap*R^2/4 := by
    change len^2*cap/(4*(1/R)^2) = _
    field_simp
  rw [scale] at bound
  change |(1/2+h/(s.heightDen : Rat))-1/2| ≤ _
  rw [add_sub_cancel_left,abs_div,abs_of_pos hPos]
  apply (div_le_iff₀ hPos).mpr
  apply bound.trans
  rw [mesaScale_heightDen_value o]
  change len^2*cap*R^2/4 ≤ 1/4096*(1024*len^4*cap*R^2)
  have lenSq : 1 ≤ len^2 := by
    dsimp only [len]
    nlinarith only [sq_nonneg (s.side : Rat),Nat.cast_nonneg (α := Rat) s.side]
  have bigger : len^2 ≤ len^4 := by
    have t := mul_le_mul_of_nonneg_left lenSq (sq_nonneg len)
    nlinarith only [t]
  have grow := mul_le_mul_of_nonneg_right bigger (show 0 ≤ cap*R^2 from mul_nonneg capPos.le (sq_nonneg _))
  nlinarith only [grow]

set_option maxHeartbeats 1500000 in
theorem oracle_gradient_small (o : MesaOracle) (p : Point) (axis : Fin 2) :
    |o.scale.gradient (staircasePicture o.source) p axis| ≤ 1/2048 := by
  let s := o.scale
  let len := (s.side : Rat)+1
  let cap := 4*(s.side : Rat)+2
  let R := (s.radiusDen : Rat)
  obtain ⟨lenOne,capPos,rOne,hPos⟩ := smoothingSize_core o
  have rPos : 0 < R := by dsimp only [R]; linarith only [rOne]
  obtain ⟨spanPos,spanUpper⟩ := mesaScale_span_bounds o
  let sites := staircaseSites s.side ×ˢ staircaseSites s.side
  let q := s.inset p
  let g := smoothedGradient sites (heightSample s.side (staircasePicture o.source)) s.radius q.1 q.2
  have bound := smoothedGradient_abs_le sites (heightSample s.side (staircasePicture o.source)) cap
    s.radius q.1 q.2 capPos.le (mesaScale_radius_small o).1
    (heightSample_abs_le s.side (staircasePicture o.source))
  have size : (sites.card : Rat) = len^2 := by
    simp only [sites,Finset.card_product,staircaseSites_card,Nat.cast_mul,Nat.cast_add,Nat.cast_one,len,pow_two]
  rw [size] at bound
  have scale : len^2*cap/(2*s.radius) = len^2*cap*R/2 := by
    change len^2*cap/(2*(1/R)) = _
    field_simp
  rw [scale] at bound
  change |s.span/(s.heightDen : Rat)*(if axis = 0 then g.1 else g.2)| ≤ _
  rw [abs_mul,abs_of_nonneg (div_nonneg (by linarith only [spanPos]) hPos.le)]
  have bound' : |if axis = 0 then g.1 else g.2| ≤ len^2*cap*R/2 := by
    split <;> first | exact bound.1 | exact bound.2
  apply (mul_le_mul_of_nonneg_left bound' (div_nonneg (by linarith only [spanPos]) hPos.le)).trans
  rw [div_mul_eq_mul_div]
  apply (div_le_iff₀ hPos).mpr
  rw [mesaScale_heightDen_value o]
  change s.span*(len^2*cap*R/2) ≤ (1/2048)*(1024*len^4*cap*R^2)
  have spanSq : s.span ≤ len^2 := by
    dsimp only [len]
    nlinarith only [spanUpper,sq_nonneg (s.side : Rat),Nat.cast_nonneg (α := Rat) s.side]
  have rSq : R ≤ R^2 := by
    have h := mul_le_mul_of_nonneg_left rOne rPos.le
    nlinarith only [h]
  have t := mul_le_mul spanSq rSq rPos.le (sq_nonneg len)
  have h := mul_le_mul_of_nonneg_right t (show 0 ≤ len^2*cap from mul_nonneg (sq_nonneg _) capPos.le)
  nlinarith only [h]

end TFNP.QuadraticKKT.StaircaseSmoothing
