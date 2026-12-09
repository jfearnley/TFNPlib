import TFNP.Reductions.TuckerToLeaf.ParityGraph

/-! # Reflection of faces in the Tucker graph’s antipodal quotient -/

namespace TFNP.Tucker

theorem reflectFace_length (bounds : List Nat) (face : LatticeFace) :
    (reflectFace bounds face).length = face.length := by simp [reflectFace]

theorem reflectFace_eraseIdx (bounds : List Nat) (face : LatticeFace) (i : Nat) (fits : i < face.length) :
    reflectFace bounds (face.eraseIdx i) = (reflectFace bounds face).eraseIdx (face.length - 1 - i) := by
  unfold reflectFace
  rw [← List.eraseIdx_map, List.eraseIdx_eq_take_drop_succ, List.reverse_append, List.reverse_drop, List.reverse_take,
    List.eraseIdx_eq_take_drop_succ, List.length_map]
  have same : face.length - (i + 1) = face.length - 1 - i := by omega
  have next : face.length - i = face.length - 1 - i + 1 := by omega
  rw [same, next]

theorem reflectPoint_zip (bounds : List Nat) (point : LatticePoint) (length : point.length = bounds.length) :
    (reflectPoint bounds point).zip bounds = refinedReflect (point.zip bounds) := by
  induction bounds generalizing point with
  | nil => obtain rfl := List.length_eq_zero_iff.mp length; rfl
  | cons b rest ih =>
    cases point with
    | nil => simp at length
    | cons v tail => exact congrArg ((2 * b - v, b) :: ·) (ih tail (by simpa using length))

theorem reflectPoint_twice (bounds : List Nat) (point : LatticePoint)
    (fits : List.Forall₂ (fun v b => v ≤ 2 * b) point bounds) : reflectPoint bounds (reflectPoint bounds point) = point := by
  induction fits with
  | nil => rfl
  | @cons v b tail rest head _ ih =>
    change (2 * b - (2 * b - v)) :: reflectPoint rest (reflectPoint rest tail) = v :: tail
    rw [ih, Nat.sub_sub_self head]

theorem reflectFace_twice (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    reflectFace bounds (reflectFace bounds face) = face := by
  unfold reflectFace
  rw [List.map_reverse, List.reverse_reverse, List.map_map]
  calc
    _ = face.map id := List.map_congr_left fun p hp => reflectPoint_twice bounds p (faceValid_point bounds face valid p hp)
    _ = _ := List.map_id _

private theorem axisSpans_reflect (bounds : List Nat) (first last : LatticePoint)
    (firstWidth : first.length = bounds.length) (lastWidth : last.length = bounds.length) :
    axisSpans bounds (reflectPoint bounds last) (reflectPoint bounds first) =
      (axisSpans bounds first last).map AxisSpan.reflect := by
  induction bounds generalizing first last with
  | nil =>
    obtain rfl := List.length_eq_zero_iff.mp firstWidth
    obtain rfl := List.length_eq_zero_iff.mp lastWidth
    rfl
  | cons b rest ih =>
    cases first with
    | nil => simp at firstWidth
    | cons lo lower =>
      cases last with
      | nil => simp at lastWidth
      | cons hi upper =>
        exact congrArg (AxisSpan.reflect ⟨lo, hi, b⟩ :: ·)
          (ih lower upper (by simpa using firstWidth) (by simpa using lastWidth))

theorem faceSpans_reflect (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    faceSpans bounds (reflectFace bounds face) = (faceSpans bounds face).map AxisSpan.reflect := by
  have start : (reflectFace bounds face).headD [] = reflectPoint bounds (face.getLastD []) := by
    simp only [reflectFace, List.headD_eq_head?, List.head?_reverse, List.getLastD_eq_getLast?, List.getLast?_map]
    cases face.getLast? <;> rfl
  have finish : (reflectFace bounds face).getLastD [] = reflectPoint bounds (face.headD []) := by
    simp only [reflectFace, List.getLastD_eq_getLast?, List.getLast?_reverse, List.headD_eq_head?, List.head?_map]
    cases face.head? <;> rfl
  have nonempty := faceValid_nonempty bounds face valid
  have firstIn : face.headD [] ∈ face := by cases face <;> simp_all
  have lastIn : face.getLastD [] ∈ face := by
    cases face with
    | nil => contradiction
    | cons p rest => rw [List.getLastD_cons]; exact List.getLastD_mem_cons
  rw [faceSpans, start, finish]
  exact axisSpans_reflect bounds (face.headD []) (face.getLastD [])
    (faceValid_point bounds face valid _ firstIn).length_eq (faceValid_point bounds face valid _ lastIn).length_eq

theorem boundaryCarrier_reflectFace (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    boundaryCarrier (faceSpans bounds (reflectFace bounds face)) =
      (boundaryCarrier (faceSpans bounds face)).map (fun (d, sign) => (d, !sign)) := by
  rw [faceSpans_reflect bounds face valid, boundaryCarrier_reflect _ (faceValid_spans bounds face valid)]

private theorem reflectPoint_within (bounds : List Nat) (point : LatticePoint)
    (within : List.Forall₂ (fun v b => v ≤ 2 * b) point bounds) :
    List.Forall₂ (fun v b => v ≤ 2 * b) (reflectPoint bounds point) bounds := by
  induction within with
  | nil => exact .nil
  | cons _ _ ih => exact .cons (Nat.sub_le _ _) ih

private theorem reflectPoint_reverses_order (bounds : List Nat) (p q : LatticePoint) (order : PointBelow p q)
    (withinP : List.Forall₂ (fun v b => v ≤ 2 * b) p bounds) (withinQ : List.Forall₂ (fun v b => v ≤ 2 * b) q bounds) :
    PointBelow (reflectPoint bounds q) (reflectPoint bounds p) := by
  refine ⟨?_, fun h => order.2 ?_⟩
  · apply List.forall₂_of_length_eq_of_get
      ((reflectPoint_within bounds q withinQ).length_eq.trans (reflectPoint_within bounds p withinP).length_eq.symm)
    intro i hi hj
    have iBound : i < bounds.length := ((reflectPoint_within bounds q withinQ).length_eq) ▸ hi
    have iP : i < p.length := withinP.length_eq.symm ▸ iBound
    have iQ : i < q.length := withinQ.length_eq.symm ▸ iBound
    have ordered := order.1.get iP iQ
    change p[i] ≤ q[i] at ordered
    change (reflectPoint bounds q)[i] ≤ (reflectPoint bounds p)[i]
    simp only [reflectPoint, List.getElem_map, List.getElem_zip]
    exact Nat.sub_le_sub_left ordered _
  · rw [← reflectPoint_twice bounds p withinP, ← reflectPoint_twice bounds q withinQ, h]

theorem reflectFace_valid (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    faceValid bounds (reflectFace bounds face) = true := by
  have within := faceValid_point bounds face valid
  apply faceValid_of_parts bounds (reflectFace bounds face)
  · simpa [reflectFace] using faceValid_nonempty bounds face valid
  · unfold reflectFace
    rw [List.isChain_reverse, List.isChain_map]
    exact (faceValid_ordered bounds face valid).imp_of_mem_imp
      (fun p q hp hq order => reflectPoint_reverses_order bounds p q order (within p hp) (within q hq))
  · intro p hp
    obtain ⟨point, mem, rfl⟩ := List.mem_map.mp (by simpa [reflectFace] using hp)
    exact reflectPoint_within bounds point (within point mem)
  · rw [faceSpans_reflect bounds face valid]
    intro axis hp
    obtain ⟨old, ho, rfl⟩ := List.mem_map.mp hp
    exact old.reflect_valid (faceValid_spans bounds face valid old ho)

theorem canonicalFace_valid (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true) :
    faceValid bounds (canonicalFace bounds face) = true := by
  rw [canonicalFace]
  split
  · exact valid
  · exact reflectFace_valid bounds face valid

theorem canonicalFace_reflect (bounds : List Nat) (face : LatticeFace) (valid : faceValid bounds face = true)
    (boundary : boundaryCarrier (faceSpans bounds face) ≠ none) :
    canonicalFace bounds (reflectFace bounds face) = canonicalFace bounds face := by
  have carrier := boundaryCarrier_reflectFace bounds face valid
  cases original : boundaryCarrier (faceSpans bounds face) with
  | none => contradiction
  | some c =>
    rcases c with ⟨d, sign⟩
    cases sign <;> simp [canonicalFace, faceCarrier, carrier, original, reflectFace_twice bounds face valid]

end TFNP.Tucker
