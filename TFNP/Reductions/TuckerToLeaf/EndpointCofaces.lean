import TFNP.Reductions.TuckerToLeaf.DistinctCofaces

/-! # Extending a Kuhn face by a vertex before its first or after its last vertex -/

namespace TFNP.Tucker

def endpointCoface (face : LatticeFace) (axis : Nat) (up : Bool) : LatticeFace :=
  if up then face ++ [(face.getLastD []).modify axis (· + 1)]
  else (face.headD []).modify axis (· - 1) :: face

private theorem endAnchor {face : LatticeFace} (nonempty : face ≠ []) :
    extensionAnchor face face.length = face.getLastD [] := by
  have count := List.length_pos_iff.mpr nonempty
  simp only [extensionAnchor, Nat.ne_of_gt count, ↓reduceIte, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?]

private theorem insertedLast {α : Type} (a : α) (l : List α) (fallback : α) {i : Nat} (inside : i < l.length) :
    (l.insertIdx i a).getLastD fallback = l.getLastD fallback := by
  rw [List.getLastD_eq_getLast?, List.getLastD_eq_getLast?, List.getLast?_eq_getElem?, List.getLast?_eq_getElem?,
    List.length_insertIdx_of_le_length inside.le, Nat.add_sub_cancel]
  have count : l.length - 1 < l.length := by omega
  have wider : l.length < (l.insertIdx i a).length := by simp [List.length_insertIdx_of_le_length inside.le]
  rw [List.getElem?_eq_getElem wider, List.getElem?_eq_getElem count, List.getElem_insertIdx_of_gt inside]

private theorem insertedHead {α : Type} (a : α) (l : List α) (fallback : α) {i : Nat} (positive : 0 < i) :
    (l.insertIdx i a).headD fallback = l.headD fallback := by
  cases l with
  | nil => cases i with
    | zero => contradiction
    | succ i => rfl
  | cons p rest => cases i with
    | zero => contradiction
    | succ i => rfl

theorem faceSpans_insert_between (bounds : List Nat) (face : LatticeFace) (point : LatticePoint)
    {i : Nat} (inside : i + 1 < face.length) :
    faceSpans bounds (face.insertIdx (i+1) point) = faceSpans bounds face := by
  unfold faceSpans
  rw [insertedHead _ _ _ (Nat.zero_lt_succ i), insertedLast _ _ _ inside]

private theorem isChain_insert_between {α : Type} {r : α → α → Prop} {l : List α} (ordered : l.IsChain r)
    (a : α) {i : Nat} (fits : i + 1 < l.length) (left : r (l[i]'(by omega)) a) (right : r a l[i+1]) :
    (l.insertIdx (i+1) a).IsChain r := by
  induction l generalizing i with
  | nil => simp at fits
  | cons p rest ih =>
    cases rest with
    | nil => simp at fits
    | cons q tail =>
      obtain ⟨head, later⟩ := List.isChain_cons_cons.mp ordered
      cases i with
      | zero => exact List.isChain_cons_cons.mpr ⟨left, List.isChain_cons_cons.mpr ⟨right, later⟩⟩
      | succ i =>
        have inTail : i+1 < (q :: tail).length := by simp at fits ⊢; omega
        have tailChain := ih later inTail left right
        exact List.isChain_cons_cons.mpr ⟨head, tailChain⟩

theorem faceValid_insert_between {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    (point : LatticePoint) {i : Nat} (inside : i+1 < face.length)
    (left : PointBelow (face[i]'(by omega)) point) (right : PointBelow point face[i+1]) :
    faceValid bounds (face.insertIdx (i+1) point) = true := by
  have nonempty : face.insertIdx (i+1) point ≠ [] := by
    apply List.length_pos_iff.mp
    rw [List.length_insertIdx_of_le_length inside.le]
    omega
  apply faceValid_of_parts _ _ nonempty
    (isChain_insert_between (faceValid_ordered _ _ good) point inside left right)
  · intro p hp
    rcases List.eq_or_mem_of_mem_insertIdx hp with rfl | original
    · have bound := faceValid_point _ _ good _ (List.getElem_mem inside)
      apply List.forall₂_of_length_eq_of_get (right.1.length_eq.trans bound.length_eq)
      intro j hj hb
      have mid : j < face[i+1].length := right.1.length_eq ▸ hj
      exact (right.1.get hj mid).trans (bound.get mid hb)
    · exact faceValid_point _ _ good _ original
  · rw [faceSpans_insert_between bounds face point inside]
    exact faceValid_spans _ _ good

theorem endpointCoface_candidate {face : LatticeFace} (nonempty : face ≠ []) {i : Nat} (up : Bool)
    (fits : i < (if up then face.getLastD [] else face.headD []).length) :
    (endpointCoface face i up, if up then face.length else 0) ∈ unitCofaceCandidates face := by
  apply List.mem_flatMap.mpr
  cases up
  · refine ⟨0, List.mem_range.mpr (Nat.zero_lt_succ _), List.mem_map.mpr ⟨i, ?_, rfl⟩⟩
    exact List.mem_range.mpr fits
  · refine ⟨face.length, List.mem_range.mpr (Nat.lt_succ_self _), List.mem_map.mpr ⟨i, ?_, ?_⟩⟩
    · rw [List.mem_range, endAnchor nonempty]
      exact fits
    · have count := List.length_pos_iff.mpr nonempty
      simp [endAnchor nonempty, endpointCoface, List.insertIdx_length_self, Nat.ne_of_gt count]

private theorem coface_endpoint_of_position {face higher : LatticeFace} {position : Nat}
    (nonempty : face ≠ []) (candidate : (higher, position) ∈ unitCofaceCandidates face)
    (atEnd : position = 0 ∨ position = face.length) :
    ∃ (axis : Nat) (up : Bool), axis < (if up then face.getLastD [] else face.headD []).length ∧
      higher = endpointCoface face axis up := by
  obtain ⟨j, _, atPosition⟩ := List.mem_flatMap.mp candidate
  obtain ⟨axis, fits, built⟩ := List.mem_map.mp atPosition
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj built
  have axisBound := List.mem_range.mp fits
  rcases atEnd with rfl | rfl
  · exact ⟨axis, false, axisBound, rfl⟩
  · have first := Nat.ne_of_gt (List.length_pos_iff.mpr nonempty)
    rw [endAnchor nonempty] at axisBound
    refine ⟨axis, true, axisBound, ?_⟩
    simp [first, endAnchor nonempty, endpointCoface, List.insertIdx_length_self]

private theorem coface_internal_endpoints {face higher : LatticeFace} {position : Nat}
    (candidate : (higher, position) ∈ unitCofaceCandidates face) (first : 0 < position) (last : position < face.length) :
    higher.headD [] = face.headD [] ∧ higher.getLastD [] = face.getLastD [] := by
  obtain ⟨j, _, atPosition⟩ := List.mem_flatMap.mp candidate
  obtain ⟨axis, _, built⟩ := List.mem_map.mp atPosition
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj built
  exact ⟨insertedHead _ _ _ first, insertedLast _ _ _ last⟩

/-- An internal insertion leaves both endpoints fixed, so it cannot change the carrier. -/
theorem coface_different_carrier_is_endpoint {bounds : List Nat} {face higher : LatticeFace} {position : Nat}
    (nonempty : face ≠ []) (candidate : (higher, position) ∈ unitCofaceCandidates face)
    (distinct : faceCarrier bounds higher ≠ faceCarrier bounds face) :
    ∃ (axis : Nat) (up : Bool), axis < (if up then face.getLastD [] else face.headD []).length ∧
      higher = endpointCoface face axis up := by
  apply coface_endpoint_of_position nonempty candidate
  by_contra! inside
  obtain ⟨fits, erase⟩ := unitCofaceCandidate_erase candidate
  have count : face.length = higher.length - 1 := by rw [← erase, List.length_eraseIdx_of_lt fits]
  obtain ⟨left, right⟩ := coface_internal_endpoints candidate (by omega) (by omega)
  apply distinct
  unfold faceCarrier faceSpans
  rw [left, right]

/-- A chain with only unit steps can be extended to a coface only at its endpoints. -/
theorem coface_unit_rise_is_endpoint {bounds : List Nat} {face higher : LatticeFace} {position : Nat}
    (nonempty : face ≠ []) (valid : faceValid bounds higher = true)
    (rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face)
    (candidate : (higher, position) ∈ unitCofaceCandidates face) :
    ∃ (axis : Nat) (up : Bool), axis < (if up then face.getLastD [] else face.headD []).length ∧
      higher = endpointCoface face axis up := by
  apply coface_endpoint_of_position nonempty candidate
  by_contra! inside
  obtain ⟨fits, erase⟩ := unitCofaceCandidate_erase candidate
  have count : face.length = higher.length - 1 := by rw [← erase, List.length_eraseIdx_of_lt fits]
  obtain ⟨left, right⟩ := coface_internal_endpoints candidate (by omega) (by omega)
  have steps := rank_span_ge_dimension higher (faceValid_ordered _ _ valid)
  rw [left, right, rise] at steps
  have length := List.length_pos_iff.mpr nonempty
  unfold faceDimension at steps
  omega

def AxisSpan.extend (span : AxisSpan) (up : Bool) : AxisSpan :=
  if up then { span with upper := span.upper + 1 } else { span with lower := span.lower - 1 }

/-- When a new endpoint is inserted, only the span of the chosen axis changes. -/
theorem endpointCoface_spans {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    (axis : Nat) (up : Bool) :
    faceSpans bounds (endpointCoface face axis up) =
      (faceSpans bounds face).modify axis (·.extend up) := by
  have nonempty := faceValid_nonempty _ _ good
  have p := (faceValid_point _ _ good _ (faceHead_mem face nonempty)).length_eq
  have q := (faceValid_point _ _ good _ (faceLast_mem face nonempty)).length_eq
  cases up with
  | false =>
    simp only [endpointCoface, Bool.false_eq_true, ↓reduceIte]
    change axisSpans bounds ((face.headD []).modify axis (· - 1))
      (((face.headD []).modify axis (· - 1) :: face).getLastD []) = _
    rw [← List.insertIdx_zero, insertedLast _ _ _ (List.length_pos_iff.mpr nonempty)]
    apply List.ext_getElem
    · simp only [axisSpans, List.length_zipWith, List.length_zip, List.length_modify, faceSpans_length _ _ good,
        p, q, min_self]
    · intro i hi hj
      simp only [axisSpans, List.getElem_zipWith, List.getElem_zip, List.getElem_modify, faceSpans, AxisSpan.extend,
        Bool.false_eq_true, ↓reduceIte]
      split <;> rfl
  | true =>
    simp only [endpointCoface, ↓reduceIte]
    have head : (face ++ [(face.getLastD []).modify axis (· + 1)]).headD [] = face.headD [] := by
      cases face <;> simp_all
    have last : (face ++ [(face.getLastD []).modify axis (· + 1)]).getLastD [] =
        (face.getLastD []).modify axis (· + 1) := by simp
    rw [faceSpans, head, last]
    apply List.ext_getElem
    · simp only [axisSpans, List.length_zipWith, List.length_zip, List.length_modify,
        faceSpans_length _ _ good, p, q, min_self]
    · intro i hi hj
      simp only [axisSpans, List.getElem_zipWith, List.getElem_zip, List.getElem_modify, faceSpans, AxisSpan.extend,
        ↓reduceIte]
      split <;> rfl

private theorem prepend_step (point : LatticePoint) {axis : Nat} (fits : axis < point.length)
    (positive : 0 < point[axis]) : PointBelow (point.modify axis (· - 1)) point := by
  constructor
  · apply List.forall₂_of_length_eq_of_get (by simp)
    intro i hi after
    change (point.modify axis (· - 1))[i]'hi ≤ point[i]'after
    rw [List.getElem_modify _ _ _ _ hi]
    split <;> omega
  · intro eq
    have v := getElem_congr_coll (i := axis) (w := fits) eq.symm
    rw [List.getElem_modify_eq] at v
    omega

/-- For an endpoint coface to be valid, the chosen axis must be stationary in the old face,
and the new vertex must move within the box. -/
theorem endpointCoface_valid_iff {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    (axis : Nat) (fits : axis < (faceSpans bounds face).length) (up : Bool) :
    faceValid bounds (endpointCoface face axis up) = true ↔
      let span := (faceSpans bounds face)[axis]
      span.lower = span.upper ∧ (if up then span.upper < 2*span.middle else 0 < span.lower) := by
  let span := (faceSpans bounds face)[axis]
  have hspan := faceValid_spans _ _ good span (List.getElem_mem fits)
  have nonempty := faceValid_nonempty _ _ good
  let first := face.headD []
  let last := face.getLastD []
  have firstOK := faceValid_point _ _ good first (faceHead_mem face nonempty)
  have lastOK := faceValid_point _ _ good last (faceLast_mem face nonempty)
  have inBounds : axis < bounds.length := faceSpans_length _ _ good ▸ fits
  have hf : axis < first.length := firstOK.length_eq.symm ▸ inBounds
  have hl : axis < last.length := lastOK.length_eq.symm ▸ inBounds
  have coords : span = ⟨first[axis], last[axis], bounds[axis]⟩ := faceSpans_at _ _ good _ inBounds
  have prop := endpointCoface_spans good axis up
  change faceValid bounds (endpointCoface face axis up) = true ↔
    span.lower = span.upper ∧ (if up then span.upper < 2*span.middle else 0 < span.lower)
  constructor
  · intro valid
    have idx : axis < (faceSpans bounds (endpointCoface face axis up)).length := by simpa [prop] using fits
    have new := faceValid_spans _ _ valid _ (List.getElem_mem idx)
    have read : (faceSpans bounds (endpointCoface face axis up))[axis] = span.extend up := by
      simp [prop, span]
    rw [read] at new
    obtain ⟨_, asc, _, _⟩ := hspan
    cases up with
    | false =>
      have positive : 0 < first[axis] := by
        by_contra! zero
        have unchanged : first.modify axis (· - 1) = first := by
          rw [List.modify_eq_set, List.getElem?_eq_getElem hf, Option.getD_some]
          rw [show first[axis] - 1 = first[axis] by omega, List.set_getElem_self hf]
        have nodup := validFace_nodup valid
        change (first.modify axis (· - 1) :: face).Nodup at nodup
        rw [unchanged, List.nodup_cons] at nodup
        exact nodup.1 (faceHead_mem face nonempty)
      have pos : 0 < span.lower := by rw [coords]; exact positive
      simp only [AxisSpan.extend, Bool.false_eq_true, ↓reduceIte, AxisSpan.Valid] at new ⊢
      omega
    | true =>
      simp only [AxisSpan.extend, ↓reduceIte, AxisSpan.Valid] at new ⊢
      omega
  · rintro ⟨equal, move⟩
    have newSpan : (span.extend up).Valid := by
      obtain ⟨pos, lo, hi, _⟩ := hspan
      cases up <;> simp only [AxisSpan.extend, Bool.false_eq_true, ↓reduceIte, AxisSpan.Valid] at move ⊢ <;> omega
    have allSpans : ∀ a ∈ faceSpans bounds (endpointCoface face axis up), a.Valid := by
      rw [prop]
      intro a member
      obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp member
      rw [List.getElem_modify]
      split
      · rename_i eq
        subst i
        exact newSpan
      · exact faceValid_spans _ _ good _ (List.getElem_mem _)
    have ordered := faceValid_ordered _ _ good
    cases up with
    | false =>
      have positive : 0 < first[axis] := by simpa only [coords, Bool.false_eq_true, ↓reduceIte] using move
      change faceValid bounds (first.modify axis (· - 1) :: face) = true
      refine faceValid_of_parts _ _ (by simp) ?_ ?_ allSpans
      · apply List.isChain_cons.mpr ⟨?_, ordered⟩
        intro p hp
        have same : p = first := by
          cases face <;> simp_all [first]
        exact same ▸ prepend_step first hf positive
      · intro p member
        rcases List.mem_cons.mp member with rfl | inside
        · apply List.forall₂_of_length_eq_of_get (by simp [firstOK.length_eq])
          intro i hi hb
          change (first.modify axis (· - 1))[i]'hi ≤ 2 * bounds[i]
          rw [List.getElem_modify]
          have old := firstOK.get (i := i) (firstOK.length_eq.symm ▸ hb) hb
          change first[i]'(firstOK.length_eq.symm ▸ hb) ≤ 2 * bounds[i] at old
          split <;> omega
        · exact faceValid_point _ _ good _ inside
    | true =>
      have room : last[axis] < 2*bounds[axis] := by simpa only [coords, ↓reduceIte] using move
      change faceValid bounds (face ++ [last.modify axis (· + 1)]) = true
      refine faceValid_of_parts _ _ (by simp) ?_ ?_ allSpans
      · apply List.isChain_append.mpr ⟨ordered, List.IsChain.singleton _, ?_⟩
        intro p hp q hq
        have sameP : p = last := by
          have eq : face.getLast? = some p := hp
          simp only [last, List.getLastD_eq_getLast?, eq, Option.getD_some]
        have sameQ : q = last.modify axis (· + 1) := (Option.mem_some_iff.mp hq).symm
        rw [sameP, sameQ]
        exact PointBelow.bump last hl
      · intro p member
        rcases List.mem_append.mp member with inside | added
        · exact faceValid_point _ _ good _ inside
        · obtain rfl := List.mem_singleton.mp added
          apply List.forall₂_of_length_eq_of_get (by simp [lastOK.length_eq])
          intro i hi hb
          change (last.modify axis (· + 1))[i]'hi ≤ 2 * bounds[i]
          rw [List.getElem_modify]
          have old := lastOK.get (i := i) (lastOK.length_eq.symm ▸ hb) hb
          change last[i]'(lastOK.length_eq.symm ▸ hb) ≤ 2 * bounds[i] at old
          split
          · rename_i eq
            subst i
            omega
          · exact old

end TFNP.Tucker
