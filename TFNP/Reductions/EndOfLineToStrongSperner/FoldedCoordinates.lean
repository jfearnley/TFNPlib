import TFNP.Reductions.EndOfLineToStrongSperner.FoldedPathGeometry

/-! # Relate the flat StrongSperner point to the two fold schedules -/

namespace TFNP.PlanarPath

def readFoldedPoint (last depth : Nat) (point : List Nat) : AxisPoint (Nat × List Nat) :=
  let yAux := point.take depth
  let rest := point.drop depth
  let xAux := rest.take depth
  let xy := rest.drop depth
  (min last (xy[1]?.getD 0),yAux,min last (xy[0]?.getD 0),xAux)

theorem foldedPlanarLimits (last : Nat) (steps : List FoldStep) :
    (axisOrder (axisOrder planarAxes steps) steps).map (foldedLimit (yFoldLimit steps last) steps last) =
      List.replicate steps.length 7 ++ List.replicate steps.length 7 ++ [last,last] := by
  rw [axisOrder_limits]
  change List.replicate steps.length 7 ++
    (axisOrder planarAxes steps).map (foldedLimit (planarLimit last) steps last) = _
  rw [axisOrder_limits,List.append_assoc]
  rfl

theorem readFoldedPoint_vector (last : Nat) (steps : List FoldStep) (coordinates : List Nat)
    (length : steps.length+steps.length ≤ coordinates.length) :
    let d := steps.length
    let p := readFoldedPoint last d coordinates
    let tail := (coordinates.drop d).drop d
    (axisOrder (axisOrder planarAxes steps) steps).map (foldedCoordinate (yCapCoordinate steps) steps p) =
      coordinates.take d ++ (coordinates.drop d).take d ++ [min last (tail[0]?.getD 0),min last (tail[1]?.getD 0)] := by
  let d := steps.length
  let p := readFoldedPoint last d coordinates
  have yLen : p.2.1.length = steps.length := by
    change (coordinates.take d).length = d
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have xLen : p.2.2.2.length = steps.length := by
    change ((coordinates.drop d).take d).length = d
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  dsimp only
  rw [axisOrder_coordinates _ _ _ _ yLen]
  change p.2.1 ++ (axisOrder planarAxes steps).map (foldedCoordinate baseCoordinate steps (swapCoordinates p)) = _
  rw [axisOrder_coordinates _ _ _ _ xLen,List.append_assoc]
  rfl

theorem readFoldedPoint_bounds (last depth : Nat) (point : List Nat)
    (length : depth + depth ≤ point.length) (around : ∀ c ∈ point, c ≤ 7) :
    foldBounds last depth (readFoldedPoint last depth point) ∧
      foldBounds last depth (swapCoordinates (readFoldedPoint last depth point)) := by
  have yLen : (point.take depth).length = depth := by
    rw [List.length_take,Nat.min_eq_left (by omega)]
  have xLen : ((point.drop depth).take depth).length = depth := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by omega)]
  exact ⟨⟨min_le_left ..,yLen,fun c h => around c (List.mem_of_mem_take h)⟩,
    ⟨min_le_left ..,xLen,fun c h => around c (List.mem_of_mem_drop (List.mem_of_mem_take h))⟩⟩

theorem readFoldedPoint_near (last depth : Nat) (p q : List Nat)
    (near : ∀ i : Nat, p[i]?.getD 0 ≤ q[i]?.getD 0+1) :
    foldNear (readFoldedPoint last depth p) (readFoldedPoint last depth q) ∧
      foldNear (swapCoordinates (readFoldedPoint last depth p)) (swapCoordinates (readFoldedPoint last depth q)) := by
  have dropped (head : Nat) (i : Nat) :
      (p.drop head)[i]?.getD 0 ≤ (q.drop head)[i]?.getD 0+1 := by
    rw [List.getElem?_drop,List.getElem?_drop]
    exact near _
  have taken (a b : List Nat) (close : ∀ i : Nat, a[i]?.getD 0 ≤ b[i]?.getD 0+1) (i : Nat) :
      (a.take depth)[i]?.getD 0 ≤ (b.take depth)[i]?.getD 0+1 := by
    rw [List.getElem?_take,List.getElem?_take]
    split
    · exact close i
    · simp
  have clamped (i : Nat) :
      min last (((p.drop depth).drop depth)[i]?.getD 0) ≤
        min last (((q.drop depth).drop depth)[i]?.getD 0)+1 := by
    have close := near (depth+(depth+i))
    simp only [List.getElem?_drop]
    omega
  exact ⟨⟨clamped 1,taken p q near⟩,⟨clamped 0,taken _ _ (dropped depth)⟩⟩

theorem foldedPathLabel_read (x : EndOfLine.Instance) (p : List Nat)
    (length : let steps := (axisFoldSchedule (refinementSide x)).2; steps.length+steps.length ≤ p.length) :
    let (last,steps) := axisFoldSchedule (refinementSide x)
    let axes := axisOrder (axisOrder planarAxes steps) steps
    foldedPathLabel (x,p) = axes.map (foldedPathSign x steps (readFoldedPoint last steps.length p)) := by
  let schedule := axisFoldSchedule (refinementSide x)
  let steps := schedule.2
  let d := steps.length
  have yLen : (p.take d).length = d := by
    rw [List.length_take,Nat.min_eq_left (by dsimp [d,steps,schedule]; omega)]
  have xLen : ((p.drop d).take d).length = d := by
    rw [List.length_take,List.length_drop,Nat.min_eq_left (by dsimp [d,steps,schedule]; omega)]
  unfold foldedPathLabel
  simp only [List.splitAt_eq,refinedSignPair_eq]
  exact label_replay x steps (min schedule.1 (((p.drop d).drop d)[0]?.getD 0))
    (min schedule.1 (((p.drop d).drop d)[1]?.getD 0)) ((p.drop d).take d) (p.take d) xLen yLen

theorem decodeAxis_pair (steps : List FoldStep) (p : AxisPoint Other) :
    ((decodeAxis steps p).1,(decodeAxis steps p).2.1) = restoreAxis steps (p.1,p.2.1) := by
  induction steps generalizing p with
  | nil => rfl
  | cons step rest ih => exact ih (clippedFoldSample step (unpackAxis p))

theorem restorePlanarPoint_read (x : EndOfLine.Instance) (p : List Nat) :
    let (last,steps) := axisFoldSchedule (refinementSide x)
    restorePlanarPoint (x,p) = projectFolds steps (readFoldedPoint last steps.length p) := by
  let schedule := axisFoldSchedule (refinementSide x)
  let steps := schedule.2
  let input := readFoldedPoint schedule.1 steps.length p
  let vertical := decodeAxis steps input
  have yEq : vertical.1 = (restoreAxis steps (input.1,input.2.1)).1 :=
    congrArg Prod.fst (decodeAxis_pair steps input)
  have fields : vertical.2.2 = input.2.2 := decodeAxis_payload steps input
  have xEq : (decodeAxis steps (swapCoordinates vertical)).1 =
      (restoreAxis steps (input.2.2.1,input.2.2.2)).1 := by
    have restored := congrArg Prod.fst (decodeAxis_pair steps (swapCoordinates vertical))
    simpa only [swapCoordinates,fields] using restored
  have yFixed : (decodeAxis steps (swapCoordinates vertical)).2.2 = vertical.1 :=
    decodeAxis_payload steps (swapCoordinates vertical)
  unfold restorePlanarPoint
  simp only [List.splitAt_eq]
  change GridPoint.mk (restoreAxis steps (input.2.2.1,input.2.2.2)).1
      (restoreAxis steps (input.1,input.2.1)).1 = planeOfAxis (decodeAxis steps (swapCoordinates vertical))
  exact (GridPoint.mk.injEq ..).mpr ⟨xEq.symm,(yFixed.trans yEq).symm⟩

end TFNP.PlanarPath
