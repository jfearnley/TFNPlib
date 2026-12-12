import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleNormalization
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.InsetAscent

/-! # Feasible ascent in normalized coordinates -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa

theorem oracle_inset_bounds (o : MesaOracle) (p : Point) (inside : InBox p) :
    let s := o.scale
    let q := s.inset p
    (s.radius ≤ q.1 ∧ q.1 ≤ (s.side : Rat)-s.radius) ∧
      (s.radius ≤ q.2 ∧ q.2 ≤ (s.side : Rat)-s.radius) := by
  let s := o.scale
  have span : 0 ≤ s.span := (by norm_num : (0 : Rat) ≤ 1).trans (mesaScale_span_bounds o).1
  have bound (axis : Fin 2) :
      s.radius ≤ s.radius+s.span*p axis ∧ s.radius+s.span*p axis ≤ (s.side : Rat)-s.radius := by
    have lower := mul_nonneg span (inside axis).1
    have upper := (mul_le_mul_of_nonneg_left (inside axis).2 span).trans_eq (mul_one _)
    exact ⟨by linarith only [lower],by linarith only [upper,show s.span = (s.side : Rat)-2*s.radius from rfl]⟩
  exact ⟨bound 0,bound 1⟩

/-- Away from recoverable endpoints, a coordinate can move in a
direction in which the normalized objective rises. -/
theorem oracle_feasible_axis (o : MesaOracle) (p : Point) (inside : InBox p)
    (valid : o.source.valid = true) (ready : checkMeteredSource o.source = none)
    (noAnswer : ¬∃ answer, decodeStaircaseEndpoint o.source (o.scale.inset p).1 = some answer ∧
      EndOfPotentialLine.IsSolution o.source answer) :
    let g := o.scale.gradient (staircasePicture o.source) p
    let threshold := 1/(4*(o.scale.heightDen : Rat))
    (threshold ≤ g 0 ∧ p 0 < 1) ∨ (threshold ≤ -(g 0) ∧ 0 < p 0) ∨
      (threshold ≤ g 1 ∧ p 1 < 1) ∨ (threshold ≤ -(g 1) ∧ 0 < p 1) := by
  let s := o.scale
  let q := s.inset p
  let hi := (s.side : Rat)-s.radius
  let g := smoothedGradient (staircaseSites s.side ×ˢ staircaseSites s.side)
    (heightSample s.side (staircasePicture o.source)) s.radius q.1 q.2
  let threshold := 1/(4*(s.heightDen : Rat))
  let h := s.gradient (staircasePicture o.source) p
  change (threshold ≤ h 0 ∧ p 0 < 1) ∨ (threshold ≤ -(h 0) ∧ 0 < p 0) ∨
    (threshold ≤ h 1 ∧ p 1 < 1) ∨ (threshold ≤ -(h 1) ∧ 0 < p 1)
  obtain ⟨rPos,rSmall,chart⟩ := mesaScale_radius_small o
  obtain ⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩ := oracle_inset_bounds o p inside
  have ascent : ∃ d, FeasibleAscent s.radius hi q.1 q.2 d ∧ 1/2 ≤ g.1*d.1+g.2*d.2 := by
    dsimp only [hi,g]
    rw [show s.side = staircaseSide o.source from mesaScale_side o]
    exact insetAscent o.source valid ready s.radius q.1 q.2
      rPos rSmall (by simpa only [mesaScale_side] using chart) xLo (by simpa only [mesaScale_side] using xHi)
      yLo (by simpa only [mesaScale_side] using yHi) noAnswer
  obtain ⟨d,feasible,gain⟩ := ascent
  have spanOne : 1 ≤ s.span := (mesaScale_span_bounds o).1
  have spanPos : 0 < s.span := zero_lt_one.trans_le spanOne
  have denPos : (0 : Rat) < s.heightDen := by exact_mod_cast smoothingHeightDen_pos s.side
  have normalize (v : Rat) (large : 1/4 ≤ v) : threshold ≤ (s.span/(s.heightDen : Rat))*v := by
    have product := mul_le_mul spanOne large (by norm_num) spanPos.le
    dsimp only [threshold]
    rw [div_mul_eq_mul_div,show (1 : Rat)/(4*s.heightDen) = (1/4)/(s.heightDen : Rat) by field_simp]
    exact div_le_div_of_nonneg_right (by simpa only [one_mul] using product) denPos.le
  have left (axis : Fin 2) (room : s.radius < s.radius+s.span*p axis) : 0 < p axis :=
    (pos_of_mul_pos_right (by linarith only [room] : 0 < s.span*p axis) spanPos.le)
  have right (axis : Fin 2) (room : s.radius+s.span*p axis < hi) : p axis < 1 := by
    apply lt_of_not_ge
    intro outside
    have prod := mul_le_mul_of_nonneg_left outside spanPos.le
    have sideEq : s.span = (s.side : Rat)-2*s.radius := rfl
    dsimp only [hi] at room
    linarith only [room,prod,sideEq]
  have h0 : h 0 = (s.span/(s.heightDen : Rat))*g.1 := rfl
  have h1 : h 1 = (s.span/(s.heightDen : Rat))*g.2 := rfl
  rcases feasibleAxis_of_ascent _ _ _ _ _ _ feasible gain with hx | hx | hy | hy
  · exact Or.inl ⟨h0 ▸ normalize g.1 hx.1,right 0 hx.2⟩
  · refine Or.inr (Or.inl ⟨?_,left 0 hx.2⟩)
    rw [h0,← mul_neg]
    exact normalize (-g.1) hx.1
  · exact Or.inr (Or.inr (Or.inl ⟨h1 ▸ normalize g.2 hy.1,right 1 hy.2⟩))
  · refine Or.inr (Or.inr (Or.inr ⟨?_,left 1 hy.2⟩))
    rw [h1,← mul_neg]
    exact normalize (-g.2) hy.1

end TFNP.QuadraticKKT.StaircaseSmoothing
