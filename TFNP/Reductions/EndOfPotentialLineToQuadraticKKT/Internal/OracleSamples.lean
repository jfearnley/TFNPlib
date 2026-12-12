import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleProgram
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SampleBoxCorrect
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaSampling

/-!
# Meaning of the dyadic mesa coefficients

The center plane uses the rounded half-gradient and the rounded
intercept. The height error is measured at the center, after
accounting for the linear term. The wall offsets and slopes are
exact because the wall steepness is twelve times the mesh denominator.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision Mesa

noncomputable def MesaScale.radius (s : MesaScale) : Rat := 1/s.radiusDen

noncomputable def MesaScale.span (s : MesaScale) : Rat := (s.side : Rat)-2*s.radius

noncomputable def MesaScale.inset (s : MesaScale) (p : Point) : Rat × Rat :=
  (s.radius+s.span*p 0,s.radius+s.span*p 1)

noncomputable def MesaScale.height (s : MesaScale) (path : Int × Int → Bool) (p : Point) : Rat :=
  let q := s.inset p
  1/2+smoothedHeight (staircaseSites s.side ×ˢ staircaseSites s.side) (heightSample s.side path)
    s.radius q.1 q.2/(s.heightDen : Rat)

noncomputable def MesaScale.gradient (s : MesaScale) (path : Int × Int → Bool) (p : Point) : Point :=
  let q := s.inset p
  let g := smoothedGradient (staircaseSites s.side ×ˢ staircaseSites s.side) (heightSample s.side path)
    s.radius q.1 q.2
  fun axis => (s.span/(s.heightDen : Rat))*(if axis = 0 then g.1 else g.2)

noncomputable def MesaScale.gridPosition (s : MesaScale) (x y : Nat) : Point :=
  fun axis => (if axis = 0 then (x : Rat) else y)/(s.intervals : Rat)

theorem roundScaled_floor (precision : Nat) (q : Rational) :
    roundScaled precision q = ⌊(precision : Rat)*q.toRat⌋ := by
  rw [Rational.toRat_eq_div,← mul_div_assoc,← Int.cast_natCast,← Int.cast_mul,Rat.floor_intCast_div_natCast]
  rfl

theorem roundScaled_error (precision : Nat) (q : Rational) (positive : 0 < precision) :
    |(roundScaled precision q : Rat)/(precision : Rat)-q.toRat| ≤ 1/(precision : Rat) := by
  have p : (0 : Rat) < precision := by exact_mod_cast positive
  rw [roundScaled_floor,show ((⌊(precision : Rat)*q.toRat⌋ : Int) : Rat)/(precision : Rat)-q.toRat =
    (((⌊(precision : Rat)*q.toRat⌋ : Int) : Rat)-(precision : Rat)*q.toRat)/(precision : Rat) by field_simp,
    abs_div,abs_of_pos p]
  apply div_le_div_of_nonneg_right _ p.le
  exact abs_le.mpr ⟨by linarith only [Int.lt_floor_add_one ((precision : Rat)*q.toRat)],
    by linarith only [Int.floor_le ((precision : Rat)*q.toRat)]⟩

theorem sampleBounds_endpoints (s : MesaScale) (x y : Nat)
    (rPos : 0 < s.radiusDen) (nPos : 0 < s.intervals) (room : 2 ≤ s.side*s.radiusDen) :
    let b := s.sampleBounds x y
    let q := s.inset (s.gridPosition x y)
    ((b.xLo : Rat)/b.den = q.1-s.radius ∧ (b.xHi : Rat)/b.den = q.1+s.radius) ∧
      ((b.yLo : Rat)/b.den = q.2-s.radius ∧ (b.yHi : Rat)/b.den = q.2+s.radius) := by
  have r : (0 : Rat) < s.radiusDen := by exact_mod_cast rPos
  have n : (0 : Rat) < s.intervals := by exact_mod_cast nPos
  have scale : (((s.side*s.radiusDen-2 : Nat) : Rat)) =
      (s.side : Rat)*(s.radiusDen : Rat)-2 := by push_cast [Nat.cast_sub room]; rfl
  dsimp only [MesaScale.sampleBounds,MesaScale.inset,MesaScale.gridPosition,MesaScale.span,MesaScale.radius]
  simp only [↓reduceIte,show (1 : Fin 2) ≠ 0 by decide,
    Nat.cast_add,Nat.cast_mul,Nat.cast_ofNat,scale]
  constructor <;> constructor <;> field_simp <;> ring

noncomputable def MesaScale.centerSample (s : MesaScale) (center : Int × Int × Int) (x y : Nat) : Sample :=
  let p := s.gridPosition x y
  let g := fun axis : Fin 2 => (if axis = 0 then (center.2.1 : Rat) else center.2.2)/(s.precision : Rat)
  ⟨p,g,fun _ => (center.1 : Rat)/(s.precision : Rat)+dot g p⟩

private theorem scaledGradient_value (s : MesaScale) (q : Rational)
    (rPos : 0 < s.radiusDen) (hPos : 0 < s.heightDen) (room : 2 ≤ s.side*s.radiusDen) :
    (s.sampleGradient q).toRat = (s.span/(s.heightDen : Rat))*q.toRat/2 := by
  have r : (0 : Rat) < s.radiusDen := by exact_mod_cast rPos
  have h : (0 : Rat) < s.heightDen := by exact_mod_cast hPos
  unfold MesaScale.sampleGradient MesaScale.span MesaScale.radius
  simp only [Rational.toRat_eq_div,Int.cast_mul,Nat.cast_mul,Nat.cast_sub room,Nat.cast_ofNat]
  by_cases den : q.denominator = 0
  · simp [den]
  have d : (q.denominator : Rat) ≠ 0 := by exact_mod_cast den
  field_simp
  push_cast
  ring

private theorem scaledHeight_value (s : MesaScale) (q : Rational)
    (hPos : 0 < s.heightDen) (denPos : 0 < q.denominator) :
    (s.sampleHeight q).toRat = 1/2+q.toRat/(s.heightDen : Rat) := by
  have h : (0 : Rat) < s.heightDen := by exact_mod_cast hPos
  have d : (0 : Rat) < q.denominator := by exact_mod_cast denPos
  unfold MesaScale.sampleHeight
  simp only [Rational.toRat_eq_div,Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,
    Nat.cast_mul,Nat.cast_ofNat]
  field_simp

theorem centerSample_error (s : MesaScale) (path : Int × Int → Bool) (sample : BoxSample) (x y : Nat)
    (pPos : 0 < s.precision) (nPos : 0 < s.intervals)
    (rPos : 0 < s.radiusDen) (hPos : 0 < s.heightDen) (room : 2 ≤ s.side*s.radiusDen)
    (validHeight : 0 < sample.height.denominator)
    (sampleEq : let p := s.inset (s.gridPosition x y)
      let sites := staircaseSites s.side ×ˢ staircaseSites s.side
      let height := heightSample s.side path
      sample.height.toRat = smoothedHeight sites height s.radius p.1 p.2 ∧
        (sample.dx.toRat,sample.dy.toRat) = smoothedGradient sites height s.radius p.1 p.2) :
    let m := s.centerSample (s.centerPlane sample x y) x y
    (∀ axis, |m.gradient axis-(s.gradient path m.location axis)/2| ≤ 1/(s.precision : Rat)) ∧
    (∀ face, |m.intercept face-s.height path m.location| ≤ 1/(s.precision : Rat)) := by
  let center := s.centerPlane sample x y
  let p := s.gridPosition x y
  let m := s.centerSample center x y
  obtain ⟨heightEq,gradientEq⟩ := sampleEq
  let a := s.sampleGradient sample.dx
  let b := s.sampleGradient sample.dy
  let h := s.sampleHeight sample.height
  let gx := roundScaled s.precision a
  let gy := roundScaled s.precision b
  let offset : Rational := ⟨gx*(x : Int)+gy*(y : Int),s.intervals⟩
  let mulH := h.mulRaw ⟨s.precision,1⟩
  have denH : 0 < h.denominator := Nat.mul_pos (Nat.mul_pos (by decide) hPos) validHeight
  have mulDen : 0 < mulH.denominator := Rational.mulRaw_pos denH Nat.zero_lt_one
  have v : (0 : Rat) < s.precision := by exact_mod_cast pPos
  have n : (0 : Rat) < s.intervals := by exact_mod_cast nPos
  have hEq : h.toRat = s.height path p := by
    rw [scaledHeight_value s sample.height hPos validHeight,heightEq]
    exact rfl
  have xEq : a.toRat = s.gradient path p 0/2 := by
    rw [scaledGradient_value s sample.dx rPos hPos room,MesaScale.gradient,← gradientEq]
    rfl
  have yEq : b.toRat = s.gradient path p 1/2 := by
    rw [scaledGradient_value s sample.dy rPos hPos room,MesaScale.gradient,← gradientEq]
    rfl
  constructor
  · intro axis
    have splitAxis : axis = 0 ∨ axis = 1 := by
      have inside := axis.isLt
      rcases (show axis.val = 0 ∨ axis.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases splitAxis with rfl | rfl
    · change |(gx : Rat)/(s.precision : Rat)-s.gradient path p 0/2| ≤ _
      rw [← xEq]
      exact roundScaled_error s.precision a pPos
    · change |(gy : Rat)/(s.precision : Rat)-s.gradient path p 1/2| ≤ _
      rw [← yEq]
      exact roundScaled_error s.precision b pPos
  · intro face
    have offEq : offset.toRat = (s.precision : Rat)*dot m.gradient p := by
      dsimp only [offset,m,MesaScale.centerSample,p,MesaScale.gridPosition,dot]
      rw [Rational.toRat_eq_div,Fin.sum_univ_two]
      simp only [↓reduceIte,ite_eq_right (show (1 : Fin 2) ≠ 0 by decide),
        Int.cast_add,Int.cast_mul,Int.cast_natCast]
      change (((gx : Rat)*(x : Rat)+(gy : Rat)*(y : Rat))/(s.intervals : Rat)) =
        (s.precision : Rat)*((gx : Rat)/(s.precision : Rat)*((x : Rat)/(s.intervals : Rat))+
          (gy : Rat)/(s.precision : Rat)*((y : Rat)/(s.intervals : Rat)))
      field_simp
    have hMul : mulH.toRat = (s.precision : Rat)*s.height path p := by
      dsimp only [mulH]
      rw [Rational.mulRaw_toRat,hEq]
      simp only [Rational.toRat_eq_div,Int.cast_natCast,Nat.cast_one,div_one]
      ring
    have approximate := roundScaled_error 1 (mulH.subRaw offset) (by decide)
    simp only [Nat.cast_one,div_one] at approximate
    rw [Rational.subRaw_toRat mulDen nPos,hMul,offEq] at approximate
    let qa := roundScaled 1 (mulH.subRaw offset)
    have eq : (qa : Rat)/(s.precision : Rat)+dot m.gradient p-s.height path p =
        ((qa : Rat)-((s.precision : Rat)*s.height path p-(s.precision : Rat)*dot m.gradient p))/
          (s.precision : Rat) := by
      field_simp
      ring
    change |(qa : Rat)/(s.precision : Rat)+dot m.gradient p-s.height path p| ≤ _
    rw [eq,abs_div,abs_of_pos v]
    exact div_le_div_of_nonneg_right approximate v.le

end TFNP.QuadraticKKT.StaircaseSmoothing
