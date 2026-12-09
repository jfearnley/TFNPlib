import TFNP.Reductions.TuckerToLeaf.EndpointCofaces
import TFNP.Reductions.TuckerToLeaf.StationaryAxes

/-! # Carrier changes under endpoint extensions -/

namespace TFNP.Tucker

private theorem farthestSide_of_last {axes : List AxisSpan} {axis : Nat} {sign : Bool}
    (fits : axis < axes.length) (side : axes[axis].side = some sign)
    (later : ∀ j (hj : j < axes.length), axis < j → (axes[j]'hj).side = none) :
    farthestSide axes = some (axis, sign) := by
  cases h : farthestSide axes with
  | none =>
    have absent := (farthestSide_none axes).mp h _ (List.getElem_mem fits)
    rw [side] at absent
    contradiction
  | some pair =>
    obtain ⟨d, s⟩ := pair
    obtain ⟨⟨hd, first⟩, after⟩ := farthestSide_spec h
    have equal : d = axis := by
      rcases lt_trichotomy d axis with less | same | more
      · have conflict := after axis fits less
        rw [side] at conflict
        contradiction
      · exact same
      · have conflict := later d hd more
        rw [first] at conflict
        contradiction
    subst d
    rw [side] at first
    exact congrArg (fun b => some (axis, b)) (Option.some.inj first).symm

private theorem AxisSpan.extend_from_center_side {span : AxisSpan} (valid : span.Valid)
    (center : span.side = none) (up : Bool) : (span.extend up).side = some up := by
  obtain ⟨lo, hi⟩ := AxisSpan.center_of_no_side valid center
  have positive := valid.1
  have down : span.middle - 1 < span.middle := by omega
  cases up <;> simp [AxisSpan.extend, AxisSpan.side, lo, hi, down]

theorem endpointCoface_noWall {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    {axis : Nat} (fits : axis < (faceSpans bounds face).length) (up : Bool)
    (valid : faceValid bounds (endpointCoface face axis up) = true) :
    ((faceSpans bounds (endpointCoface face axis up)).any AxisSpan.wall = false) ↔
      ∀ j (hj : j < (faceSpans bounds face).length), j ≠ axis → ((faceSpans bounds face)[j]'hj).wall = false := by
  have spans := endpointCoface_spans good axis up
  have permitted := (endpointCoface_valid_iff good axis fits up).mp valid
  let axes := faceSpans bounds face
  let span := axes[axis]'fits
  have movedOff : (span.extend up).wall = false := by
    have boundsOK := faceValid_spans _ _ good span (List.getElem_mem fits)
    change span.lower = span.upper ∧ (if up then span.upper < 2 * span.middle else 0 < span.lower) at permitted
    obtain ⟨fixed, move⟩ := permitted
    have positive := boundsOK.1
    have upper := boundsOK.2.2.1
    cases up <;> simp only [AxisSpan.extend, AxisSpan.wall, Bool.false_eq_true, ↓reduceIte, Bool.or_eq_false_iff,
      beq_eq_false_iff_ne] at move ⊢ <;> omega
  rw [spans, List.any_eq_false]
  change (∀ a ∈ axes.modify axis (·.extend up), ¬a.wall = true) ↔ _
  constructor
  · intro all j hj different
    have idx : j < (axes.modify axis (·.extend up)).length := by simpa using hj
    have no := all _ (List.getElem_mem idx)
    rw [List.getElem_modify_ne _ _ (Ne.symm different)] at no
    exact Bool.eq_false_iff.mpr no
  · intro others a member
    obtain ⟨j, hj, rfl⟩ := List.mem_iff_getElem.mp member
    rw [List.getElem_modify]
    split
    · rename_i same
      subst j
      exact Bool.eq_false_iff.mp movedOff
    · rename_i different
      exact Bool.eq_false_iff.mp (others _ _ (Ne.symm different))

theorem faceCarrier_eq_box_iff_noWall {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) :
    faceCarrier bounds face = (bounds.length, true) ↔ (faceSpans bounds face).any AxisSpan.wall = false := by
  constructor
  · intro top
    by_contra! no
    have yes : (faceSpans bounds face).any AxisSpan.wall = true := by
      cases eq : (faceSpans bounds face).any AxisSpan.wall <;> simp_all
    obtain ⟨d, sign, carrier⟩ := boundaryCarrier_some _ (faceValid_spans _ _ good) yes
    have wall := (faceCarrier_nonempty_boundary good).mp (by rw [carrier]; exact Option.some_ne_none _)
    rw [top] at wall
    exact (Nat.lt_irrefl _) wall
  · intro clear
    simp [faceCarrier, boundaryCarrier, clear]

/-- Extending a boundary face along an axis after the carrier index puts it in the
hemisphere of that axis, with sign determined by the chosen endpoint. -/
theorem endpointCoface_later_carrier {bounds : List Nat} {face : LatticeFace} (good : faceValid bounds face = true)
    {d axis : Nat} {sign : Bool} (carrier : faceCarrier bounds face = (d, sign)) (after : d < axis)
    (fits : axis < (faceSpans bounds face).length) (up : Bool) :
    faceValid bounds (endpointCoface face axis up) = true ∧
      faceCarrier bounds (endpointCoface face axis up) = (axis, up) := by
  let axes := faceSpans bounds face
  have idx : axis < bounds.length := faceSpans_length bounds face good ▸ fits
  obtain ⟨oldSide, j, hj, rank, onWall⟩ := boundary_axes_spec good carrier (lt_trans after idx)
  have selected := (farthestSide_spec oldSide).2 axis fits after
  have limits := faceValid_spans _ _ good axes[axis] (List.getElem_mem fits)
  obtain ⟨lo, hi⟩ := AxisSpan.center_of_no_side limits selected
  have positive := limits.1
  have valid : faceValid bounds (endpointCoface face axis up) = true := by
    apply (endpointCoface_valid_iff good axis fits up).mpr
    refine ⟨lo.trans hi.symm, ?_⟩
    cases up with
    | false =>
      change 0 < axes[axis].lower
      omega
    | true =>
      change axes[axis].upper < 2 * axes[axis].middle
      omega
  have spans := endpointCoface_spans good axis up
  have modified : axis < (axes.modify axis (·.extend up)).length := by simpa using fits
  have side : ((axes.modify axis (·.extend up))[axis]'modified).side = some up := by
    rw [List.getElem_modify_eq]
    exact AxisSpan.extend_from_center_side limits selected up
  have last : farthestSide (axes.modify axis (·.extend up)) = some (axis, up) := by
    apply farthestSide_of_last modified side
    intro i hi later
    rw [List.getElem_modify_ne _ _ (by omega : axis ≠ i)]
    exact (farthestSide_spec oldSide).2 i (by simpa using hi) (by omega)
  refine ⟨valid, ?_⟩
  have wall : (axes.modify axis (·.extend up)).any AxisSpan.wall = true := by
    have jnew : j < (axes.modify axis (·.extend up)).length := by simpa using hj
    refine List.any_eq_true.mpr ⟨_, List.getElem_mem jnew, ?_⟩
    rw [List.getElem_modify_ne _ _ (by omega : axis ≠ j)]
    exact onWall
  unfold faceCarrier
  rw [spans]
  change (boundaryCarrier (axes.modify axis (·.extend up))).getD _ = _
  simp [boundaryCarrier, wall, last]

private theorem AxisSpan.extend_preserves_side {span : AxisSpan} {up sign : Bool}
    (valid : (span.extend up).Valid) (side : span.side = some sign) :
    (span.extend up).side = some sign := by
  have lowered : (span.extend up).lower ≤ span.lower := by cases up <;> simp [AxisSpan.extend]
  have raised : span.upper ≤ (span.extend up).upper := by cases up <;> simp [AxisSpan.extend]
  have middle : (span.extend up).middle = span.middle := by cases up <;> rfl
  have unit := valid.2.2.2
  unfold AxisSpan.side at side ⊢
  split at side
  · have wasLow : span.lower < span.middle := by assumption
    have stillLow : (span.extend up).lower < (span.extend up).middle := by omega
    simpa only [stillLow, ↓reduceIte] using side
  · split at side
    · have wasHigh : span.middle < span.upper := by assumption
      have above : (span.extend up).middle < (span.extend up).upper := by omega
      have notLow : ¬(span.extend up).lower < (span.extend up).middle := by omega
      simpa only [notLow, above, ↓reduceIte] using side
    · contradiction

/-- A boundary endpoint extension stays in the same carrier exactly when it uses an
axis through the carrier index and leaves some wall of the face intact. -/
theorem endpointCoface_same_boundary_iff {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) {d axis : Nat} {sign : Bool} (carrier : faceCarrier bounds face = (d, sign))
    (wall : d < bounds.length) (fits : axis < (faceSpans bounds face).length) (up : Bool)
    (valid : faceValid bounds (endpointCoface face axis up) = true) :
    faceCarrier bounds (endpointCoface face axis up) = (d, sign) ↔
      axis ≤ d ∧ ∃ (j : Nat) (hj : j < (faceSpans bounds face).length), j ≠ axis ∧
        ((faceSpans bounds face)[j]'hj).wall = true := by
  let old := faceSpans bounds face
  let new := faceSpans bounds (endpointCoface face axis up)
  have changed := endpointCoface_spans good axis up
  change new = old.modify axis (·.extend up) at changed
  have sameLen : new.length = old.length := by rw [changed, List.length_modify]
  constructor
  · intro rank
    have before : axis ≤ d := by
      by_contra! after
      have eq := (endpointCoface_later_carrier good carrier after fits up).2.symm.trans rank
      exact (Nat.ne_of_gt after) (congrArg Prod.fst eq)
    refine ⟨before, ?_⟩
    by_contra! no
    have none := (endpointCoface_noWall good fits up valid).mpr fun j hj different => Bool.eq_false_iff.mpr (no j hj different)
    have eq := ((faceCarrier_eq_box_iff_noWall valid).mpr none).symm.trans rank
    exact (Nat.ne_of_gt wall) (congrArg Prod.fst eq)
  · rintro ⟨before, j, hj, different, wallJ⟩
    have stillBoundary : new.any AxisSpan.wall = true := by
      have jfit : j < new.length := sameLen ▸ hj
      refine List.any_eq_true.mpr ⟨_, List.getElem_mem jfit, ?_⟩
      simp only [changed, List.getElem_modify_ne _ _ (Ne.symm different)]
      exact wallJ
    obtain ⟨⟨dfit, wasSide⟩, after⟩ := farthestSide_spec (boundary_axes_spec good carrier wall).1
    have dnew : d < new.length := sameLen ▸ dfit
    have side : new[d].side = some sign := by
      by_cases equal : axis = d
      · subst axis
        have extended : new[d] = (old[d]'dfit).extend up := by simp only [changed, List.getElem_modify_eq]
        have limits : new[d].Valid := faceValid_spans _ _ valid _ (List.getElem_mem dnew)
        rw [extended] at limits ⊢
        exact AxisSpan.extend_preserves_side limits wasSide
      · simpa only [changed, List.getElem_modify_ne _ _ equal] using wasSide
    have far := farthestSide_of_last dnew side (fun j hj later => by
      simp only [changed, List.getElem_modify_ne _ _ (by omega : axis ≠ j)]
      exact after j (sameLen.symm ▸ hj) later)
    change (boundaryCarrier new).getD (bounds.length, true) = (d, sign)
    simp [boundaryCarrier, stillBoundary, far]

end TFNP.Tucker
