import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleAscent

/-! # Rounded samples on the normalized grid -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa

def MesaOracle.gridCenter (o : MesaOracle) (x y : Nat) : Int × Int × Int :=
  let s := o.scale
  s.centerPlane (sampleBox (o.source,s.sampleBounds x y)) x y

noncomputable def MesaOracle.gridSample (o : MesaOracle) (i : GridAddress o.scale.intervals) : Sample :=
  o.scale.centerSample (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val

theorem gridSample_location (o : MesaOracle) (i : GridAddress o.scale.intervals) :
    (o.gridSample i).location = gridPoint i := by
  funext axis
  change (if axis = 0 then ((i 0).val : Rat) else ((i 1).val : Rat))/(o.scale.intervals : Rat) = _
  fin_cases axis <;> rfl

theorem gridSample_error (o : MesaOracle) (i : GridAddress o.scale.intervals) :
    let sample := o.gridSample i
    let path := staircasePicture o.source
    (∀ axis, |sample.gradient axis-(o.scale.gradient path (gridPoint i) axis)/2| ≤ 1/(o.scale.precision : Rat)) ∧
      (∀ face, |sample.intercept face-o.scale.height path (gridPoint i)| ≤ 1/(o.scale.precision : Rat)) := by
  let s := o.scale
  let x := (i 0).val
  let y := (i 1).val
  let b := s.sampleBounds x y
  let sample := sampleBox (o.source,b)
  let p := gridPoint i
  let q := s.inset p
  have nPos := mesaScale_intervals_pos o
  have rPos : 0 < s.radiusDen := smoothingRadiusDen_pos s.side
  have hPos : 0 < s.heightDen := smoothingHeightDen_pos s.side
  have room : 2 ≤ s.side*s.radiusDen :=
    (by decide : 2 ≤ 16).trans ((mesaScale_side_large o).trans (Nat.le_mul_of_pos_right s.side rPos))
  have denPos : 0 < b.den := Nat.mul_pos rPos nPos
  have location : s.gridPosition x y = p := gridSample_location o i
  have ⟨⟨left,right⟩,⟨bottom,top⟩⟩ := sampleBounds_endpoints s x y rPos nPos room
  rw [location] at left right bottom top
  obtain ⟨⟨xLo,xHi⟩,⟨yLo,yHi⟩⟩ := oracle_inset_bounds o p (gridPoint_in_box nPos i)
  have bounds (z : Rat) (lo : s.radius ≤ z) (hi : z ≤ (s.side : Rat)-s.radius) :
      0 ≤ z-s.radius ∧ z+s.radius ≤ (b.side : Rat) := by
    exact ⟨sub_nonneg.mpr lo,le_sub_iff_add_le.mp hi⟩
  have ⟨xLow,xHigh⟩ := bounds q.1 xLo xHi
  have ⟨yLow,yHigh⟩ := bounds q.2 yLo yHi
  obtain ⟨positive,small,_⟩ := mesaScale_radius_small o
  have correct := sampleBox_correct o.source b denPos s.radius q.1 q.2 positive
    (by linarith only [small]) left right bottom top xLow xHigh yLow yHigh
  have denHeight : 0 < sample.height.denominator := by
    change 0 < (((s.side*s.radiusDen-2)*x+2*s.intervals-(s.side*s.radiusDen-2)*x)*
      ((s.side*s.radiusDen-2)*y+2*s.intervals-(s.side*s.radiusDen-2)*y)*(2*b.den))*(2*b.den)
    have : 0 < s.intervals := nPos
    simp only [Nat.add_sub_cancel_left]
    positivity
  have sampleEq :
      let q := s.inset (s.gridPosition x y)
      let sites := staircaseSites s.side ×ˢ staircaseSites s.side
      let height := heightSample s.side (staircasePicture o.source)
      sample.height.toRat = smoothedHeight sites height s.radius q.1 q.2 ∧
        (sample.dx.toRat,sample.dy.toRat) = smoothedGradient sites height s.radius q.1 q.2 := by
    dsimp only
    rw [location]
    exact correct
  have estimate := centerSample_error s (staircasePicture o.source) sample x y
    (mesaScale_precision_pos o) nPos rPos hPos room denHeight sampleEq
  change (∀ axis, |(o.gridSample i).gradient axis-
    (s.gradient (staircasePicture o.source) (o.gridSample i).location axis)/2| ≤ _) ∧
    (∀ face, |(o.gridSample i).intercept face-s.height (staircasePicture o.source) (o.gridSample i).location| ≤ _)
    at estimate
  rwa [gridSample_location] at estimate

end TFNP.QuadraticKKT.StaircaseSmoothing
