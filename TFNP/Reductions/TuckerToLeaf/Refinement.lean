import TFNP.Problems.Tucker

/-!
# Antipodal rounding for an even subdivision of a Tucker grid

Mark the midpoint planes by doubling each axis bound. Round down in the
interior. At a boundary point, use the side of the first boundary coordinate
to choose between rounding down and up. Reflection switches those choices.
Points in a common unit cell still round to points at distance at most one
in each original coordinate.
-/

namespace TFNP.Tucker

/-- A coordinate on the refined grid paired with its original upper bound. -/
abbrev RefinedPoint := List (Nat × Nat)

def refinedBoundary (point : RefinedPoint) : Bool :=
  point.any fun (coord, bound) => coord == 0 || coord == 2 * bound

def refinedReflect (point : RefinedPoint) : RefinedPoint :=
  point.map fun (coord, bound) => (2 * bound - coord, bound)

def refinedRoundUp : RefinedPoint → Bool
  | [] => false
  | (coord, bound) :: rest =>
    if coord == 0 then false else if coord == 2 * bound then true else refinedRoundUp rest

def roundCoordinate (up : Bool) (coord : Nat) : Nat := (coord + if up then 1 else 0) / 2

def roundRefined (point : RefinedPoint) : List Nat :=
  point.map fun (coord, _) => roundCoordinate (refinedRoundUp point) coord

theorem roundCoordinate_range (up : Bool) {coord bound : Nat} (fits : coord ≤ 2 * bound) :
    roundCoordinate up coord ≤ bound := by
  cases up <;> simp [roundCoordinate] <;> omega

theorem roundCoordinate_adjacent (up down : Bool) {a b : Nat} (ab : a ≤ b + 1) (ba : b ≤ a + 1) :
    roundCoordinate up a ≤ roundCoordinate down b + 1 ∧ roundCoordinate down b ≤ roundCoordinate up a + 1 := by
  cases up <;> cases down <;> simp [roundCoordinate] <;> omega

theorem roundCoordinate_reflect (up : Bool) {coord bound : Nat} (fits : coord ≤ 2 * bound) :
    roundCoordinate up coord + roundCoordinate (!up) (2 * bound - coord) = bound := by
  cases up <;> simp [roundCoordinate] <;> omega

theorem refinedRoundUp_reflect (point : RefinedPoint)
    (positive : ∀ p ∈ point, 0 < p.2) (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2)
    (boundary : refinedBoundary point = true) : refinedRoundUp (refinedReflect point) = !refinedRoundUp point := by
  induction point with
  | nil => simp [refinedBoundary] at boundary
  | cons head rest ih =>
    rcases head with ⟨coord, bound⟩
    have hPos := positive (coord, bound) (by simp)
    have hFit := fits (coord, bound) (by simp)
    change 0 < bound at hPos
    change coord ≤ 2 * bound at hFit
    by_cases low : coord = 0
    · subst coord
      have nz : 2 * bound ≠ 0 := by omega
      simp [refinedReflect, refinedRoundUp, nz]
    by_cases high : coord = 2 * bound
    · subst coord
      simp [refinedReflect, refinedRoundUp, low]
    have notLow : 2 * bound - coord ≠ 0 := by omega
    have notHigh : 2 * bound - coord ≠ 2 * bound := by omega
    have restBoundary : refinedBoundary rest = true := by
      simpa [refinedBoundary, low, high] using boundary
    have reversed := ih (fun p hp => positive p (by simp [hp])) (fun p hp => fits p (by simp [hp])) restBoundary
    simpa [refinedReflect, refinedRoundUp, low, high, notLow, notHigh] using reversed

theorem refinedBoundary_of_roundUp (point : RefinedPoint) (up : refinedRoundUp point = true) :
    refinedBoundary point = true := by
  induction point with
  | nil => simp [refinedRoundUp] at up
  | cons p rest ih =>
    rcases p with ⟨coord, bound⟩
    by_cases low : coord = 0
    · simp [refinedBoundary, low]
    by_cases high : coord = 2 * bound
    · simp [refinedBoundary, high]
    have tail := ih (by simpa [refinedRoundUp, low, high] using up)
    change ((coord == 0 || coord == 2 * bound) || refinedBoundary rest) = true
    simp [tail]

theorem refinedReflect_bounds (point : RefinedPoint) : (refinedReflect point).map Prod.snd = point.map Prod.snd := by
  simp [refinedReflect, List.map_map, Function.comp_def]

theorem refinedReflect_fits (point : RefinedPoint) : ∀ p ∈ refinedReflect point, p.1 ≤ 2 * p.2 := by
  intro p present
  obtain ⟨⟨coord, bound⟩, _, rfl⟩ := List.mem_map.mp present
  exact Nat.sub_le _ _

theorem refinedReflect_twice (point : RefinedPoint) (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2) :
    refinedReflect (refinedReflect point) = point := by
  simp only [refinedReflect, List.map_map]
  calc
    _ = point.map id := by
      apply List.map_congr_left
      intro p hp
      rcases p with ⟨coord, bound⟩
      have within := fits _ hp
      change (2 * bound - (2 * bound - coord), bound) = (coord, bound)
      congr 1
      omega
    _ = _ := List.map_id _

theorem roundRefined_reflect (point : RefinedPoint)
    (positive : ∀ p ∈ point, 0 < p.2) (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2)
    (boundary : refinedBoundary point = true) :
    (roundRefined point).zipWith (· + ·) (roundRefined (refinedReflect point)) = point.map Prod.snd := by
  have switches := refinedRoundUp_reflect point positive fits boundary
  unfold roundRefined
  rw [switches]
  generalize h : refinedRoundUp point = up
  clear h boundary positive switches
  induction point with
  | nil => rfl
  | cons head rest ih =>
    rcases head with ⟨coord, bound⟩
    have headFits := fits (coord, bound) (by simp)
    have tailFits : ∀ p ∈ rest, p.1 ≤ 2 * p.2 := fun p hp => fits p (by simp [hp])
    simp only [refinedReflect, List.map_cons, List.zipWith_cons_cons]
    rw [roundCoordinate_reflect up headFits]
    exact congrArg (bound :: ·) (ih tailFits)

theorem roundRefined_on_boundary (point : RefinedPoint) (boundary : refinedBoundary point = true) :
    ((roundRefined point).zip (point.map Prod.snd)).any (fun (coord, bound) => coord == 0 || coord == bound) = true := by
  obtain ⟨⟨coord, bound⟩, member, side⟩ := List.any_eq_true.mp boundary
  have pair : (roundCoordinate (refinedRoundUp point) coord, bound) ∈ (roundRefined point).zip (point.map Prod.snd) := by
    unfold roundRefined
    rw [List.zip_map']
    exact List.mem_map.mpr ⟨(coord, bound), member, rfl⟩
  apply List.any_eq_true.mpr
  refine ⟨_, pair, ?_⟩
  change (coord == 0 || coord == 2 * bound) = true at side
  obtain rfl | rfl := by simpa only [Bool.or_eq_true, beq_iff_eq] using side
  · cases refinedRoundUp point <;> simp [roundCoordinate]
  · have eq (up : Bool) : roundCoordinate up (2 * bound) = bound := by
      cases up <;> simp only [roundCoordinate, Bool.false_eq_true, ↓reduceIte] <;> omega
    simp [eq]

end TFNP.Tucker
