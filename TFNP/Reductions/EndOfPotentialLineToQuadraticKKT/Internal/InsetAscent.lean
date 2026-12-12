import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BoundaryCharts

/-!
# Feasible ascent in the smoothed staircase

On the inset box the averaging rectangle stays within the lattice.
Near the outer edges take a direction along a verified straight
portion of the staircase. In the remaining region a reference
velocity gives a common ascent direction unless the point reveals a
recoverable endpoint.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

def FeasibleAscent (lo hi px py : Rat) (d : Rat × Rat) : Prop :=
  |d.1| ≤ 1 ∧ |d.2| ≤ 1 ∧
    (d.1 < 0 → lo < px) ∧ (0 < d.1 → px < hi) ∧
    (d.2 < 0 → lo < py) ∧ (0 < d.2 → py < hi)

private theorem averageGain_of_charts (side : Nat) (path : Int × Int → Bool) (r px py : Rat)
    (rPos : 0 < r) (small : 2*r ≤ 1)
    (xLo : 0 ≤ px-r) (xHi : px+r ≤ side) (yLo : 0 ≤ py-r) (yHi : py+r ≤ side)
    (d : Rat × Rat)
    (gain : ∀ a ∈ slices (px-r) (px+r), ∀ b ∈ slices (py-r) (py+r),
      let g := chartGradient path a.cell b.cell a.midpoint b.midpoint
      (1/2 : Rat) ≤ g.1*d.1+g.2*d.2) :
    let g := smoothedGradient (staircaseSites side ×ˢ staircaseSites side) (heightSample side path) r px py
    1/2 ≤ g.1*d.1+g.2*d.2 := by
  let f := fun (a b : Slice) => chartGradient path a.cell b.cell a.midpoint b.midpoint
  have rises := rectangleAverage_ge (fun a b => (f a b).1*d.1+(f a b).2*d.2)
    (px-r) (px+r) (py-r) (py+r) (1/2)
    (by linarith only [rPos]) (by linarith only [small])
    (by linarith only [rPos]) (by linarith only [small]) gain
  rw [rectangleAverage_linear] at rises
  dsimp only
  rw [smoothedGradient_eq_averageGradient side path r px py rPos small xLo xHi yLo yHi]
  exact rises

/-- If the input reveals no endpoint, the smoothed height has a
uniformly positive derivative in some feasible direction. -/
theorem insetAscent (source : EndOfPotentialLine.Instance) (valid : source.valid = true)
    (ready : checkMeteredSource source = none) (r px py : Rat)
    (rPos : 0 < r) (small : r ≤ 1/8)
    (radiusBound : 8*r*staircaseChartBound (staircaseSide source) ≤ 1/2)
    (xLo : r ≤ px) (xHi : px ≤ (staircaseSide source : Rat)-r)
    (yLo : r ≤ py) (yHi : py ≤ (staircaseSide source : Rat)-r)
    (noAnswer : ¬∃ answer, decodeStaircaseEndpoint source px = some answer ∧
      EndOfPotentialLine.IsSolution source answer) :
    let g := smoothedGradient (staircaseSites (staircaseSide source) ×ˢ staircaseSites (staircaseSide source))
      (heightSample (staircaseSide source) (staircasePicture source)) r px py
    ∃ d, FeasibleAscent r ((staircaseSide source : Rat)-r) px py d ∧ 1/2 ≤ g.1*d.1+g.2*d.2 := by
  let side := staircaseSide source
  let path := staircasePicture source
  let hi := (side : Rat)-r
  have sideLarge : (16 : Rat) ≤ side := by
    unfold side staircaseSide
    push_cast
    linarith only [Nat.cast_nonneg (α := Rat) (staircaseAddressLimit source)]
  have room : r < hi := by dsimp only [hi]; linarith only [sideLarge,small]
  have short : 2*r ≤ 1 := by linarith only [small]
  have xLow : 0 ≤ px-r := sub_nonneg.mpr xLo
  have yLow : 0 ≤ py-r := sub_nonneg.mpr yLo
  have xHigh : px+r ≤ side := by linarith only [xHi]
  have yHigh : py+r ≤ side := by linarith only [yHi]
  have sliceBounds (p : Rat) (lo : r ≤ p) (upper : p ≤ hi) (s : Slice)
      (member : s ∈ slices (p-r) (p+r)) :
      (p-r ≤ s.midpoint ∧ s.midpoint ≤ p+r) ∧
        (0 ≤ s.cell ∧ s.cell+1 ≤ side) ∧ InUnitCell s.cell s.midpoint := by
    have info := slices_in_interval _ _ (by linarith only [rPos]) (by linarith only [short]) s member
    refine ⟨info.midpoint_in_interval,info.cell_in_grid (sub_nonneg.mpr lo) ?_,info.midpoint_in_cell⟩
    dsimp only [hi] at upper
    linarith only [upper]
  have ge (d : Rat × Rat) (feasible : FeasibleAscent r hi px py d)
      (gain : ∀ a ∈ slices (px-r) (px+r), ∀ b ∈ slices (py-r) (py+r),
        let g := chartGradient path a.cell b.cell a.midpoint b.midpoint
        (1/2 : Rat) ≤ g.1*d.1+g.2*d.2) :
      ∃ d, FeasibleAscent r hi px py d ∧
        let g := smoothedGradient (staircaseSites side ×ˢ staircaseSites side) (heightSample side path) r px py
        1/2 ≤ g.1*d.1+g.2*d.2 :=
    ⟨d,feasible,averageGain_of_charts side path r px py rPos short xLow xHigh yLow yHigh d gain⟩
  by_cases atRight : px = hi
  · refine ge (-1,0) (by simp [FeasibleAscent,atRight,room]) ?_
    intro a ha b hb
    have xCell := sliceBounds px xLo xHi a ha
    have iNear : (side : Int)-2 ≤ a.cell := by
      have adj : (side : Rat)-2 ≤ a.cell := by dsimp only [hi] at atRight; linarith only [xCell.1.1,xCell.2.2.2,atRight,small]
      exact_mod_cast adj
    rw [chartGradient_upper source valid a.cell b.cell _ _ (Or.inl iNear)]
    norm_num
  by_cases atTop : py = hi
  · refine ge (0,-1) (by simp [FeasibleAscent,atTop,room]) ?_
    intro a ha b hb
    have yCell := sliceBounds py yLo yHi b hb
    have jNear : (side : Int)-2 ≤ b.cell := by
      have adj : (side : Rat)-2 ≤ b.cell := by dsimp only [hi] at atTop; linarith only [yCell.1.1,yCell.2.2.2,atTop,small]
      exact_mod_cast adj
    rw [chartGradient_upper source valid a.cell b.cell _ _ (Or.inr jNear)]
    norm_num
  have xInside : px < hi := lt_of_le_of_ne xHi atRight
  have yInside : py < hi := lt_of_le_of_ne yHi atTop
  obtain ⟨head,start⟩ := staircase_first_vertex source valid ready
  have atFloorCell (p : Rat) (s : Slice) (pEq : p = r) (member : s ∈ slices (p-r) (p+r)) :
      s.cell = 0 := by
    have facts := sliceBounds p (pEq.ge) (pEq.trans_le room.le) s member
    have limit : (s.cell : Rat) < 1 := by linarith only [facts.1.2,facts.2.2.1,pEq,small]
    have low : s.cell < 1 := by exact_mod_cast limit
    omega
  by_cases atLeft : px = r
  · by_cases atBottom : py = r
    · refine ge (1,0) (by simp [FeasibleAscent,xInside]) ?_
      intro a ha b hb
      have xCell := atFloorCell px a atLeft ha
      have yCell := atFloorCell py b atBottom hb
      have yMid := (sliceBounds py yLo yHi b hb).1.2
      dsimp only
      rw [xCell,yCell,chartGradient_left source valid head start 0 _ _ le_rfl,ite_eq_left rfl]
      simp only [mul_one,mul_zero,add_zero]
      linarith only [yMid,atBottom,small]
    · have yAbove := lt_of_le_of_ne yLo (Ne.symm atBottom)
      refine ge (0,-1) (by simp [FeasibleAscent,yAbove]) ?_
      intro a ha b hb
      have xCell := atFloorCell px a atLeft ha
      have mid0 : 0 ≤ a.midpoint := by linarith only [xLow,(sliceBounds px xLo xHi a ha).1.1]
      dsimp only
      rw [xCell,chartGradient_left source valid head start _ _ _ (sliceBounds py yLo yHi b hb).2.1.1]
      split <;> dsimp only <;> linarith only [mid0]
  have xAbove := lt_of_le_of_ne xLo (Ne.symm atLeft)
  have useReference (rx ry : Rat)
      (feasible : FeasibleAscent r hi px py (staircaseVelocity path rx ry))
      (closeX : |px-rx| ≤ r) (closeY : |py-ry| ≤ r) :
      ∃ d, FeasibleAscent r hi px py d ∧
        let g := smoothedGradient (staircaseSites side ×ˢ staircaseSites side) (heightSample side path) r px py
        1/2 ≤ g.1*d.1+g.2*d.2 := by
    let d := staircaseVelocity path rx ry
    refine ge d feasible ?_
    intro a ha b hb
    have xCell := sliceBounds px xLo xHi a ha
    have yCell := sliceBounds py yLo yHi b hb
    have ax : |a.midpoint-px| ≤ r := abs_le.mpr
      ⟨by linarith only [xCell.1.1],by linarith only [xCell.1.2]⟩
    have by' : |b.midpoint-py| ≤ r := abs_le.mpr
      ⟨by linarith only [yCell.1.1],by linarith only [yCell.1.2]⟩
    refine chartGradient_reference_gain source valid ready a.cell b.cell xCell.2.1.1 yCell.2.1.1
      xCell.2.1.2 yCell.2.1.2 a.midpoint b.midpoint rx ry px xCell.2.2 yCell.2.2
      (ax.trans (by linarith only [small])) ?_ noAnswer
    have xDrift : |a.midpoint-rx| ≤ 2*r := by
      have t := abs_add_le (a.midpoint-px) (px-rx)
      rw [show a.midpoint-px+(px-rx) = a.midpoint-rx by ring] at t
      linarith only [t,ax,closeX]
    have yDrift : |b.midpoint-ry| ≤ 2*r := by
      have t := abs_add_le (b.midpoint-py) (py-ry)
      rw [show b.midpoint-py+(py-ry) = b.midpoint-ry by ring] at t
      linarith only [t,by',closeY]
    have cap : 0 ≤ staircaseChartBound side := by unfold staircaseChartBound; positivity
    exact (mul_le_mul_of_nonneg_right (by linarith only [xDrift,yDrift] :
      2*(|a.midpoint-rx|+|b.midpoint-ry|) ≤ 8*r) cap).trans radiusBound
  by_cases atBottom : py = r
  · let bend := 32*(wireAddress source head : Rat)+1
    by_cases later : bend+r < px
    · refine ge (-1,0) (by simp [FeasibleAscent,xAbove]) ?_
      intro a ha b hb
      have xCell := sliceBounds px xLo xHi a ha
      have yCell := atFloorCell py b atBottom hb
      have past : 32*(wireAddress source head : Int)+1 ≤ a.cell := by
        by_contra! earlier
        have before : a.cell+1 ≤ 32*(wireAddress source head : Int)+1 := by omega
        have ref : (a.cell : Rat)+1 ≤ bend := by unfold bend; exact_mod_cast before
        linarith only [ref,xCell.1.1,xCell.2.2.2,later]
      dsimp only
      rw [yCell,chartGradient_bottom_after source valid head start _ _ _ past]
      norm_num
    · let rx := min px bend
      have before : rx ≤ bend := min_le_right ..
      have heightDir := staircaseFloor_before_vertical source valid head start rx before
      have bounded := staircaseVelocity_bound path rx 0
      apply useReference rx 0
      · exact ⟨bounded.1,bounded.2,fun _ => xAbove,fun _ => xInside,
          fun h => False.elim ((not_lt_of_ge heightDir) h),fun _ => yInside⟩
      · have nonneg : 0 ≤ px-rx := sub_nonneg.mpr (min_le_left ..)
        rw [abs_of_nonneg nonneg]
        rcases le_total px bend with left | right
        · simp only [rx,min_eq_left left,sub_self]
          exact rPos.le
        · simp only [rx,min_eq_right right]
          linarith only [le_of_not_gt later]
      · simp only [atBottom,sub_zero,abs_of_pos rPos, le_refl]
  · have yAbove := lt_of_le_of_ne yLo (Ne.symm atBottom)
    have bounded := staircaseVelocity_bound path px py
    exact useReference px py ⟨bounded.1,bounded.2,fun _ => xAbove,fun _ => xInside,
      fun _ => yAbove,fun _ => yInside⟩ (by simpa only [sub_self,abs_zero] using rPos.le)
      (by simpa only [sub_self,abs_zero] using rPos.le)

private theorem axis_gain_of_term (g d : Rat) (bounded : |d| ≤ 1) (gain : 1/4 ≤ g*d) :
    (1/4 ≤ g ∧ 0 < d) ∨ (1/4 ≤ -g ∧ d < 0) := by
  have pos : 0 < g*d := (by norm_num : (0 : Rat) < 1/4).trans_le gain
  rcases mul_pos_iff.mp pos with ⟨gPos,dPos⟩ | ⟨gNeg,dNeg⟩
  · have le : g*d ≤ g := (mul_le_mul_of_nonneg_left (abs_le.mp bounded).2 gPos.le).trans_eq (mul_one _)
    exact Or.inl ⟨gain.trans le,dPos⟩
  · have le : (-g)*(-d) ≤ -g :=
      (mul_le_mul_of_nonneg_left (by linarith only [(abs_le.mp bounded).1]) (neg_nonneg.mpr gNeg.le)).trans_eq
        (mul_one _)
    rw [neg_mul_neg] at le
    exact Or.inr ⟨gain.trans le,dNeg⟩

theorem feasibleAxis_of_ascent (lo hi px py : Rat) (g d : Rat × Rat)
    (feasible : FeasibleAscent lo hi px py d) (gain : 1/2 ≤ g.1*d.1+g.2*d.2) :
    (1/4 ≤ g.1 ∧ px < hi) ∨ (1/4 ≤ -g.1 ∧ lo < px) ∨
      (1/4 ≤ g.2 ∧ py < hi) ∨ (1/4 ≤ -g.2 ∧ lo < py) := by
  obtain ⟨bx,by',west,east,south,north⟩ := feasible
  by_cases h : 1/4 ≤ g.1*d.1
  · rcases axis_gain_of_term g.1 d.1 bx h with ⟨lo,dPos⟩ | ⟨lo,dNeg⟩
    · exact Or.inl ⟨lo,east dPos⟩
    · exact Or.inr (Or.inl ⟨lo,west dNeg⟩)
  · have term : 1/4 ≤ g.2*d.2 := by linarith only [gain,lt_of_not_ge h]
    rcases axis_gain_of_term g.2 d.2 by' term with ⟨lo,dPos⟩ | ⟨lo,dNeg⟩
    · exact Or.inr (Or.inr (Or.inl ⟨lo,north dPos⟩))
    · exact Or.inr (Or.inr (Or.inr ⟨lo,south dNeg⟩))

end TFNP.QuadraticKKT.StaircaseSmoothing
