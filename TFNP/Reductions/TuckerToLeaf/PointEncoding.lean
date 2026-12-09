import TFNP.Reductions.TuckerToLeaf.Refinement
import TFNP.Data.GridCoordinates

/-! # Encoding rounded Tucker grid points for queries and witnesses -/

namespace TFNP.Tucker

open PTime.Encoding
def encodeCoordinates (input : Instance × List Nat) : Bits :=
  GridCoordinates.encode (GridCoordinates.slotTicks input.1.bounds) input.2

theorem encodeCoordinates_length (x : Instance) (values : List Nat) :
    (encodeCoordinates (x, values)).length = values.length * x.slotWidth := by
  rw [encodeCoordinates, GridCoordinates.encode_length, GridCoordinates.slotTicks_length]
  rfl

theorem coordinates_encodeCoordinates (x : Instance) (values : List Nat) (count : values.length = x.bounds.length)
    (fits : ∀ k ∈ values, k < 2 ^ x.slotWidth) : coordinates x (encodeCoordinates (x, values)) = values := by
  have width : (GridCoordinates.slotTicks x.bounds).length = x.slotWidth := by
    rw [GridCoordinates.slotTicks_length]
    rfl
  change GridCoordinates.decode x.slotWidth x.bounds.length (encodeCoordinates (x, values)) = values
  rw [← width, ← count]
  exact GridCoordinates.decode_encode _ _ (by simpa only [width] using fits)

private theorem bounds_fit (x : Instance) (b : Nat) (present : b ∈ x.bounds) : b < 2 ^ x.slotWidth := by
  simpa only [GridCoordinates.slotTicks_length, Instance.slotWidth] using GridCoordinates.bound_fits present

def roundedPoint (input : Instance × RefinedPoint) : Bits := encodeCoordinates (input.1, roundRefined input.2)

theorem coordinates_roundedPoint (x : Instance) (point : RefinedPoint) (bounds : point.map Prod.snd = x.bounds)
    (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2) : coordinates x (roundedPoint (x, point)) = roundRefined point := by
  have length : point.length = x.bounds.length := by simpa using congrArg List.length bounds
  unfold roundedPoint
  apply coordinates_encodeCoordinates x _ (by simp [roundRefined, length])
  intro value present
  obtain ⟨⟨coord, b⟩, hk, rfl⟩ := List.mem_map.mp present
  have boundMem : b ∈ x.bounds := bounds ▸ List.mem_map.mpr ⟨(coord, b), hk, rfl⟩
  exact (roundCoordinate_range _ (fits _ hk)).trans_lt (bounds_fit x b boundMem)

theorem roundedPoint_valid (x : Instance) (variant : Variant) (valid : x.valid variant = true)
    (point : RefinedPoint) (bounds : point.map Prod.snd = x.bounds) (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2) :
    pointValid x (roundedPoint (x, point)) = true := by
  have width : x.labeling.inputWidth = x.bounds.length * x.slotWidth := by
    simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
    exact valid.1.2
  have length : point.length = x.bounds.length := by simpa using congrArg List.length bounds
  unfold pointValid
  rw [coordinates_roundedPoint x point bounds fits]
  apply Bool.and_eq_true_iff.mpr
  refine ⟨by simp [roundedPoint, encodeCoordinates_length, roundRefined, length, width], ?_⟩
  rw [← bounds]
  unfold roundRefined
  rw [List.zip_map']
  apply List.all_eq_true.mpr
  intro p hp
  obtain ⟨⟨coord, b⟩, member, rfl⟩ := List.mem_map.mp hp
  exact decide_eq_true (roundCoordinate_range _ (fits _ member))

theorem roundedPoint_near (x : Instance) (p q : RefinedPoint) (pBounds : p.map Prod.snd = x.bounds)
    (qBounds : q.map Prod.snd = x.bounds) (pFits : ∀ pair ∈ p, pair.1 ≤ 2 * pair.2)
    (qFits : ∀ pair ∈ q, pair.1 ≤ 2 * pair.2)
    (nearby : ∀ pair ∈ p.zip q, pair.1.1 ≤ pair.2.1 + 1 ∧ pair.2.1 ≤ pair.1.1 + 1) :
    near x (roundedPoint (x, p)) (roundedPoint (x, q)) = true := by
  rw [near, coordinates_roundedPoint x p pBounds pFits, coordinates_roundedPoint x q qBounds qFits]
  unfold roundRefined
  rw [List.zip_map]
  apply List.all_eq_true.mpr
  intro pair hp
  obtain ⟨⟨a, b⟩, member, rfl⟩ := List.mem_map.mp hp
  obtain ⟨ab, ba⟩ := nearby (a, b) member
  simp only [Bool.and_eq_true, decide_eq_true_eq]
  exact roundCoordinate_adjacent _ _ ab ba

theorem roundedPoint_antipodal (x : Instance) (point : RefinedPoint) (bounds : point.map Prod.snd = x.bounds)
    (fits : ∀ p ∈ point, p.1 ≤ 2 * p.2) (positive : ∀ k ∈ x.bounds, 0 < k)
    (boundary : refinedBoundary point = true) :
    antipodalPair x (roundedPoint (x, point)) (roundedPoint (x, refinedReflect point)) = true := by
  rw [antipodalPair, coordinates_roundedPoint x point bounds fits,
    coordinates_roundedPoint x (refinedReflect point) ((refinedReflect_bounds point).trans bounds) (refinedReflect_fits point)]
  refine Bool.and_eq_true_iff.mpr ⟨?_, ?_⟩
  · have sums := roundRefined_reflect point
      (fun p hp => positive p.2 (bounds ▸ List.mem_map.mpr ⟨p, hp, rfl⟩)) fits boundary
    have check (pairs : List (Nat × Nat)) :
        (pairs.zip (pairs.map fun (a, b) => a + b)).all (fun ((a, b), k) => a + b == k) = true := by
      induction pairs with
      | nil => rfl
      | cons p ps ih => rcases p with ⟨a, b⟩; simp [ih]
    have sumMap := List.map_zip_eq_zipWith (f := fun (a, b) => a + b)
      (l := roundRefined point) (l' := roundRefined (refinedReflect point))
    change _ = (roundRefined point).zipWith (· + ·) (roundRefined (refinedReflect point)) at sumMap
    rw [← bounds, ← sums, ← sumMap]
    exact check _
  · rw [← bounds]
    exact roundRefined_on_boundary point boundary

end TFNP.Tucker
