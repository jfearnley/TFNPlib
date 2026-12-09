import TFNP.Reductions.EndOfLineToStrongSperner.PlanarRoute

/-! # Put a diameter-one list of grid vertices in one square -/

namespace TFNP.PlanarPath

def cellLower (points : List GridPoint) : GridPoint :=
  let xs := points.map GridPoint.x
  let ys := points.map GridPoint.y
  ⟨xs.tail.foldl min (xs.headD 0),ys.tail.foldl min (ys.headD 0)⟩

private theorem foldMinimum (seed : Nat) (xs : List Nat) :
    xs.foldl min seed ∈ seed :: xs ∧ ∀ x ∈ seed :: xs, xs.foldl min seed ≤ x := by
  induction xs generalizing seed with
  | nil => simp
  | cons a tail ih =>
    obtain ⟨attained,least⟩ := ih (min seed a)
    change tail.foldl min (min seed a) ∈ seed :: a :: tail ∧ _
    refine ⟨?_,?_⟩
    · rcases List.mem_cons.mp attained with eq | later
      · rcases le_total seed a with left | right
        · exact List.mem_cons.mpr (Or.inl (eq.trans (min_eq_left left)))
        · exact List.mem_cons.mpr (Or.inr (List.mem_cons.mpr (Or.inl (eq.trans (min_eq_right right)))))
      · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ later)
    · intro x h
      rcases List.mem_cons.mp h with rfl | later
      · exact (least _ (List.mem_cons_self ..)).trans (min_le_left ..)
      · rcases List.mem_cons.mp later with rfl | h
        · exact (least _ (List.mem_cons_self ..)).trans (min_le_right ..)
        · exact least _ (List.mem_cons_of_mem _ h)

def closeGridPoints (p q : GridPoint) : Prop :=
  p.x ≤ q.x+1 ∧ q.x ≤ p.x+1 ∧ p.y ≤ q.y+1 ∧ q.y ≤ p.y+1

theorem cellLower_fits (points : List GridPoint) (nonempty : points ≠ [])
    (close : ∀ p ∈ points, ∀ q ∈ points, closeGridPoints p q) :
    ∀ p ∈ points,
      (cellLower points).x ≤ p.x ∧ p.x ≤ (cellLower points).x+1 ∧
      (cellLower points).y ≤ p.y ∧ p.y ≤ (cellLower points).y+1 := by
  cases points with
  | nil => contradiction
  | cons first rest =>
    have x := foldMinimum first.x (rest.map GridPoint.x)
    have y := foldMinimum first.y (rest.map GridPoint.y)
    obtain ⟨px,hx,ex⟩ := List.mem_map.mp (show _ ∈ (first::rest).map GridPoint.x from x.1)
    obtain ⟨py,hy,ey⟩ := List.mem_map.mp (show _ ∈ (first::rest).map GridPoint.y from y.1)
    intro p hp
    have xLow := x.2 p.x (List.mem_map_of_mem hp)
    have yLow := y.2 p.y (List.mem_map_of_mem hp)
    have xHigh := (close p hp px hx).1
    have yHigh := (close p hp py hy).2.2.1
    change (rest.map GridPoint.x).foldl min first.x ≤ p.x ∧
      p.x ≤ (rest.map GridPoint.x).foldl min first.x+1 ∧
      (rest.map GridPoint.y).foldl min first.y ≤ p.y ∧
      p.y ≤ (rest.map GridPoint.y).foldl min first.y+1
    exact ⟨xLow,ex ▸ xHigh,yLow,ey ▸ yHigh⟩

ptime_compile cellLower

end TFNP.PlanarPath
