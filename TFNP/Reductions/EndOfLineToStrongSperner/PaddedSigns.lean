import TFNP.Problems.StrongSperner
import TFNP.Reductions.EndOfLineToStrongSperner.FoldedCoordinates

/-! # The constant-side StrongSperner verifier preserves the folded labels -/

namespace TFNP.PlanarPath

private theorem clamp_seven (xs : List Nat) (bounds : ∀ c ∈ xs, c ≤ 7) :
    List.zipWith min (List.replicate xs.length 7) xs = xs := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [List.length_cons,List.replicate_succ,List.zipWith_cons_cons]
    rw [min_eq_right (bounds a (List.mem_cons_self ..)),ih (fun c h => bounds c (List.mem_cons_of_mem _ h))]

private theorem clamped_coordinates (last : Nat) (steps : List FoldStep) (coords : List Nat)
    (length : coords.length = steps.length+steps.length+2) (bounds : ∀ c ∈ coords, c ≤ 7) :
    let d := steps.length
    let order := axisOrder (axisOrder planarAxes steps) steps
    let point := readFoldedPoint last d coords
    order.map (foldedCoordinate (yCapCoordinate steps) steps point) =
      List.zipWith min (order.map (foldedLimit (yFoldLimit steps last) steps last)) coords := by
  let d := steps.length
  let y := coords.take d
  let rest := coords.drop d
  let x := rest.take d
  let tail := rest.drop d
  have yLen : y.length = d := by simp [y,List.length_take,Nat.min_eq_left (show d ≤ coords.length by omega)]
  have xLen : x.length = d := by
    change (rest.take d).length = d
    have inside : d ≤ rest.length := by simp [rest,List.length_drop]; omega
    rw [List.length_take,Nat.min_eq_left inside]
  have tailLen : tail.length = 2 := by simp [tail,rest,List.length_drop]; omega
  have splitCoords : y ++ (x ++ tail) = coords := by simp [y,x,tail,rest,List.take_append_drop]
  have clampY : List.zipWith min (List.replicate d 7) y = y := by
    rw [← yLen]
    exact clamp_seven y (fun c h => bounds c (List.mem_of_mem_take h))
  have clampX : List.zipWith min (List.replicate d 7) x = x := by
    rw [← xLen]
    exact clamp_seven x (fun c h => bounds c (List.mem_of_mem_drop (List.mem_of_mem_take h)))
  have lastPair : List.zipWith min [last,last] tail = [min last (tail[0]?.getD 0),min last (tail[1]?.getD 0)] := by
    cases h : tail with
    | nil => simp [h] at tailLen
    | cons a tl =>
      cases tl with
      | nil => simp [h] at tailLen
      | cons b rem =>
        have empty : rem = [] := by simpa [h] using tailLen
        subst rem
        rfl
  dsimp only
  rw [readFoldedPoint_vector _ _ _ (by omega),foldedPlanarLimits]
  change y ++ x ++ _ = List.zipWith min (List.replicate d 7 ++ List.replicate d 7 ++ [last,last]) coords
  conv_rhs => rw [← splitCoords, List.append_assoc, List.zipWith_append (by simpa using yLen.symm),
    List.zipWith_append (by simpa using xLen.symm), clampY,clampX,lastPair]
  rw [List.append_assoc]

theorem paddedSigns_agree (x : EndOfLine.Instance) (g : StrongSperner.Instance) (p : StrongSperner.Point)
    (side : g.side.length = 8)
    (width : let d := (axisFoldSchedule (refinementSide x)).2.length; g.axes.length = d+d+2)
    (valid : g.validPoint p = true)
    (eval : g.labeling.eval (p.flatMap g.thermometer) = foldedPathLabel (x,p.map List.length)) :
    g.signs p = foldedPathLabel (x,p.map List.length) := by
  let schedule := axisFoldSchedule (refinementSide x)
  let d := schedule.2.length
  let order := axisOrder (axisOrder planarAxes schedule.2) schedule.2
  let coords := p.map List.length
  let point := readFoldedPoint schedule.1 d coords
  let label := foldedPathSign x schedule.2 point
  let limit := foldedLimit (yFoldLimit schedule.2 schedule.1) schedule.2 schedule.1
  let coordinate := foldedCoordinate (yCapCoordinate schedule.2) schedule.2 point
  change g.axes.length = d+d+2 at width
  have pointOk : p.length = g.axes.length ∧ ∀ c ∈ p, c.length ≤ 7 := by
    simp only [StrongSperner.Instance.validPoint,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,
      decide_eq_true_eq,side] at valid
    exact ⟨valid.1,fun c h => Nat.le_of_lt_succ (valid.2 c h)⟩
  have length : coords.length = d+d+2 := by simpa only [coords,List.length_map,pointOk.1] using width
  have ordLen : order.length = g.axes.length := by
    rw [width]
    simp only [order,axisOrder_length,planarAxes,d,List.length_cons,List.length_nil,Nat.add_assoc]
  have bounds : ∀ c ∈ coords, c ≤ 7 := by
    intro c hc
    obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hc
    exact pointOk.2 a ha
  have atLeast : d+d ≤ coords.length := by omega
  have replay : foldedPathLabel (x,coords) = order.map label := foldedPathLabel_read x coords atLeast
  change g.labeling.eval (p.flatMap g.thermometer) = foldedPathLabel (x,coords) at eval
  have clamped : order.map coordinate = List.zipWith min (order.map limit) coords :=
    clamped_coordinates schedule.1 schedule.2 coords length bounds
  have limitLe (a : FoldedAxes (FoldedAxes Bool schedule.2) schedule.2) (seen : a ∈ order) : limit a ≤ 7 := by
    have occurs : limit a ∈ order.map limit := List.mem_map_of_mem seen
    have w := axisFoldSchedule_small (refinementSide x)
    change schedule.1 ≤ 7 at w
    rw [show order.map limit = _ from foldedPlanarLimits schedule.1 schedule.2] at occurs
    simp only [List.mem_append,List.mem_replicate,List.mem_cons,List.not_mem_nil,or_false] at occurs
    rcases occurs with (⟨_,eq⟩ | ⟨_,eq⟩) | (eq | eq) <;> omega
  have positive : 0 < schedule.1 := by
    have h : 0 < refinementSide x := by unfold refinementSide planarSide; positivity
    have chain := axisFoldSchedule_chain (refinementSide x)
    change FoldChain schedule.1 (refinementSide x) schedule.2 at chain
    cases eq : schedule.2 with
    | nil =>
      rw [eq] at chain
      change schedule.1 = refinementSide x at chain
      omega
    | cons step rest =>
      rw [eq] at chain
      have same : schedule.1 = step.chunk+2 := chain.1
      omega
  rw [replay]
  apply List.ext_getElem
  · rw [List.length_map,ordLen]
    simp [StrongSperner.Instance.signs]
  · intro i inSigns inLabels
    have iOrd : i < order.length := by simpa only [List.length_map] using inLabels
    have iCoord : i < p.length := by rwa [pointOk.1,← ordLen]
    have iCoords : i < coords.length := by simpa only [coords,List.length_map] using iCoord
    let a := order[i]'iOrd
    have physics : coordinate a = min (limit a) (p[i]'iCoord).length := by
      have inClamped : i < (List.zipWith min (order.map limit) coords).length := by
        rw [List.length_zipWith,List.length_map]; omega
      have item := congrArg (fun q : List Nat => q[i]?) clamped
      simp only [List.getElem?_eq_getElem (show i < (order.map coordinate).length by simpa),
        List.getElem?_eq_getElem inClamped,List.getElem_map,List.getElem_zipWith,Option.some.injEq] at item
      simpa only [coords,List.getElem_map] using item
    have faces := foldedPathSign_faces x schedule.1 schedule.2 (axisFoldSchedule_chain _) positive point a
    change (coordinate a = 0 → label a = true) ∧ (coordinate a = limit a → label a = false) at faces
    simp only [StrongSperner.Instance.signs,List.getElem_map,List.getElem_range,
      List.getElem?_eq_getElem iCoord,Option.getD_some,eval,replay,side]
    by_cases bottom : (p[i]'iCoord).length = 0
    · rw [beq_iff_eq.mpr bottom]
      exact (faces.1 (by rw [physics,bottom,Nat.min_zero])).symm
    · rw [beq_eq_false_iff_ne.mpr bottom]
      by_cases top : (p[i]'iCoord).length+1 = 8
      · rw [beq_iff_eq.mpr top]
        have atSeven : (p[i]'iCoord).length = 7 := by omega
        have bound := limitLe a (List.getElem_mem ..)
        exact (faces.2 (by rw [physics,atSeven,min_eq_left bound])).symm
      · rw [beq_eq_false_iff_ne.mpr top]
        simp only [Bool.false_eq_true,↓reduceIte]
        rw [List.getElem?_eq_getElem inLabels,Option.getD_some,List.getElem_map]

end TFNP.PlanarPath
