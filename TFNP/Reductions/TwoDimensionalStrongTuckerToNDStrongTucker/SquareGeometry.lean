import TFNP.Reductions.TwoDimensionalStrongTuckerToNDStrongTucker.SquareLabels

/-! # Bounded coordinates, proximity, and antipodal faces of the folded grid -/

namespace TFNP.StrongTuckerFolding

open PlanarPath

theorem gridBounds_length (x : Tucker.Instance) : (gridBounds x).length = 2 + 2 * (squarePlan x).steps.length := by
  simp only [gridBounds, gridBoundsOfPlan, List.length_cons, List.length_append, List.length_map]
  omega

theorem gridBounds_seven (x : Tucker.Instance) : ∀ v ∈ gridBounds x, v = 7 := by
  simp [gridBounds]

theorem squarePlan_chain (x : Tucker.Instance) :
    SymmetricFoldChain (evenWidthLast (squarePlan x).sourceLast) (squarePlan x).foldedLast (squarePlan x).steps :=
  (symmetricAxisSchedule_chain _).1

theorem squarePlan_margin (x : Tucker.Instance) :
    (squarePlan x).foldedLast + 2 * finalAxisMargin (squarePlan x).foldedLast = 7 :=
  finalAxisMargin_exact (symmetricAxisSchedule_small _) (symmetricAxisSchedule_chain _).2

theorem decodeSlots_eq (bounds : List Nat) (bits : Bits) :
    decodeSlots bounds bits = GridCoordinates.decode 3 bounds.length bits := by
  induction bounds generalizing bits with
  | nil => rfl
  | cons first rest ih =>
    simp only [decodeSlots, List.length_cons, GridCoordinates.decode_succ, ih]

theorem squarePoint_bounds {x : Tucker.Instance} {coords : List Nat}
    (size : coords.length = (gridBounds x).length) (inside : ∀ i ∈ coords, i ≤ 7) :
    let plan := squarePlan x
    let point := squarePoint x coords
    foldBounds plan.foldedLast plan.steps.length point ∧
      foldBounds plan.foldedLast plan.steps.length (swapFoldedSquare point) := by
  let count := (squarePlan x).steps.length
  have len : (coords.drop 2).length = 2 * count := by simp [size, gridBounds_length, count]
  have addX : ((coords.drop 2).take count).length = count := by
    rw [List.length_take, len, min_eq_left (by omega)]
  have addY : ((coords.drop 2).drop count).length = count := by
    rw [List.length_drop, len]
    omega
  exact ⟨⟨min_le_left .., addX, fun i mem => inside i (List.mem_of_mem_drop (List.mem_of_mem_take mem))⟩,
    min_le_left .., addY, fun i mem => inside i (List.mem_of_mem_drop (List.mem_of_mem_drop mem))⟩

private theorem read_take_le {a b : List Nat} (close : ∀ i : Nat, a[i]?.getD 0 ≤ b[i]?.getD 0 + 1) (k i : Nat) :
    (a.take k)[i]?.getD 0 ≤ (b.take k)[i]?.getD 0 + 1 := by
  by_cases h : i < k
  · simpa only [List.getElem?_take_of_lt h] using close i
  · rw [List.getElem?_eq_none (List.length_take_le .. |>.trans (Nat.le_of_not_gt h))]
    exact Nat.zero_le _

theorem squarePoint_near {x : Tucker.Instance} {a b : List Nat}
    (close : ∀ i : Nat, a[i]?.getD 0 ≤ b[i]?.getD 0 + 1) :
    foldNear (squarePoint x a) (squarePoint x b) ∧
      foldNear (swapFoldedSquare (squarePoint x a)) (swapFoldedSquare (squarePoint x b)) := by
  have added (i : Nat) : (a.drop 2)[i]?.getD 0 ≤ (b.drop 2)[i]?.getD 0 + 1 := by
    simpa only [List.getElem?_drop] using close (2 + i)
  refine ⟨⟨symmetricPad_near _ _ _ _ (close 0), read_take_le added _⟩, symmetricPad_near _ _ _ _ (close 1), ?_⟩
  intro i
  change ((a.drop 2).drop (squarePlan x).steps.length)[i]?.getD 0 ≤
    ((b.drop 2).drop (squarePlan x).steps.length)[i]?.getD 0 + 1
  simpa only [List.getElem?_drop] using added ((squarePlan x).steps.length + i)

private theorem pad_zero (last margin : Nat) : symmetricPad last margin 0 = 0 := by simp [symmetricPad]

private theorem pad_last {last margin : Nat} (h : last + 2 * margin = 7) : symmetricPad last margin 7 = last := by
  unfold symmetricPad
  omega

theorem squarePoint_reflect {x : Tucker.Instance} {coords : List Nat}
    (size : coords.length = (gridBounds x).length) :
    squarePoint x (coords.map (7 - ·)) =
      reflectFoldedAxis (squarePlan x).foldedLast (reflectStrip (squarePlan x).foldedLast) (squarePoint x coords) := by
  have geo := squarePlan_margin x
  let rest := (squarePlan x).foldedLast
  let margin := finalAxisMargin rest
  have positive (i : Nat) (fit : i < 2) : i < coords.length := by rw [size, gridBounds_length]; omega
  have reflection (i : Nat) (fits : i < 2) :
      symmetricPad rest margin ((coords.map (7 - ·))[i]?.getD 0) = rest - symmetricPad rest margin (coords[i]?.getD 0) := by
    simp only [List.getElem?_map, List.getElem?_eq_getElem (positive i fits), Option.map_some, Option.getD_some]
    have eq := symmetricPad_reflect rest margin (coords[i]'(positive i fits))
    change rest + 2 * margin = 7 at geo
    rw [geo] at eq
    omega
  simp only [squarePoint, reflectFoldedAxis, reflectStrip, ← List.map_drop, ← List.map_take]
  have first := reflection 0 (by decide)
  have second := reflection 1 (by decide)
  dsimp only [rest, margin] at first second
  rw [first, second]

theorem squarePoint_on_boundary {x : Tucker.Instance} {coords : List Nat}
    (edge : 0 ∈ coords ∨ 7 ∈ coords) :
    onFoldedBoundary (squarePlan x).foldedLast (stripEdge (squarePlan x).foldedLast) (squarePoint x coords) := by
  let n := (squarePlan x).steps.length
  let last := (squarePlan x).foldedLast
  let margin := finalAxisMargin last
  suffices ∀ i ∈ coords, i = 0 ∨ i = 7 →
      onFoldedBoundary last (stripEdge last) (squarePoint x coords) by
    rcases edge with zero | seven
    · exact this 0 zero (Or.inl rfl)
    · exact this 7 seven (Or.inr rfl)
  intro k member face
  obtain ⟨i, indexed⟩ := List.getElem?_of_mem member
  have hit : coords[i]?.getD 0 = k := by simp [indexed]
  have after (fits : 2 ≤ i) : k ∈ (coords.drop 2).take n ∨ k ∈ (coords.drop 2).drop n := by
    rw [← List.mem_append, List.take_append_drop]
    exact List.mem_of_getElem? (by rw [List.getElem?_drop, show 2 + (i - 2) = i by omega]; exact indexed)
  have first := pad_zero last margin
  have final := pad_last (squarePlan_margin x)
  change symmetricPad last margin (coords[0]?.getD 0) = 0 ∨
    symmetricPad last margin (coords[0]?.getD 0) = last ∨ 0 ∈ (coords.drop 2).take n ∨
    7 ∈ (coords.drop 2).take n ∨ symmetricPad last margin (coords[1]?.getD 0) = 0 ∨
    symmetricPad last margin (coords[1]?.getD 0) = last ∨ 0 ∈ (coords.drop 2).drop n ∨ 7 ∈ (coords.drop 2).drop n
  rcases (show i = 0 ∨ i = 1 ∨ 2 ≤ i by omega) with rfl | rfl | later
  · rw [hit]
    rcases face with rfl | rfl <;> tauto
  · rw [hit]
    rcases face with rfl | rfl <;> tauto
  · have inTail := after later
    rcases face with rfl | rfl <;> tauto

end TFNP.StrongTuckerFolding
