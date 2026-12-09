import TFNP.Reductions.TuckerToLeaf.CofaceCarriers

/-! # Cofaces of codimension-one faces whose adjacent steps all have unit rise -/

namespace TFNP.Tucker

private def admissibleEndpoint (bounds : List Nat) (face : LatticeFace) (key : Nat × Bool) : Prop :=
  key.1 < (faceSpans bounds face).length ∧
    faceValid bounds (endpointCoface face key.1 key.2) = true ∧
    faceCarrier bounds (endpointCoface face key.1 key.2) = faceCarrier bounds face

private def endpointNeighbor (bounds : List Nat) (face : LatticeFace) (key : Nat × Bool) : LatticeFace :=
  canonicalFace bounds (endpointCoface face key.1 key.2)

private theorem endpointNeighbor_injective {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) {a b : Nat × Bool} (aOK : admissibleEndpoint bounds face a)
    (bOK : admissibleEndpoint bounds face b) (eq : endpointNeighbor bounds face a = endpointNeighbor bounds face b) : a = b := by
  have same := canonicalFace_injective_at_carrier aOK.2.1 bOK.2.1 (aOK.2.2.trans bOK.2.2.symm) eq
  have spans := congrArg (faceSpans bounds) same
  rw [endpointCoface_spans good a.1 a.2, endpointCoface_spans good b.1 b.2] at spans
  let axes := faceSpans bounds face
  let span := axes[a.1]'aOK.1
  have atA : a.1 < (axes.modify a.1 (·.extend a.2)).length := by simpa using aOK.1
  have atB : a.1 < (axes.modify b.1 (·.extend b.2)).length := by simpa using aOK.1
  have read : (axes.modify a.1 (·.extend a.2))[a.1]'atA = (axes.modify b.1 (·.extend b.2))[a.1]'atB :=
    getElem_congr_coll spans
  rw [List.getElem_modify_eq] at read
  have move := ((endpointCoface_valid_iff good a.1 aOK.1 a.2).mp aOK.2.1).2
  change (if a.2 then span.upper < 2*span.middle else 0 < span.lower) at move
  have sameAxis : a.1 = b.1 := by
    by_contra different
    rw [List.getElem_modify_ne _ _ (Ne.symm different)] at read
    change span.extend a.2 = span at read
    generalize a.2 = up at read move
    cases up with
    | false =>
      have unchanged := congrArg AxisSpan.lower read
      change span.lower - 1 = span.lower at unchanged
      change 0 < span.lower at move
      omega
    | true =>
      have unchanged := congrArg AxisSpan.upper read
      change span.upper + 1 = span.upper at unchanged
      omega
  refine Prod.ext sameAxis ?_
  obtain ⟨i, up⟩ := a
  obtain ⟨j, down⟩ := b
  change i = j at sameAxis
  subst j
  rw [List.getElem_modify_eq] at read
  cases up <;> cases down <;> first | rfl | exfalso
  · have upper := congrArg AxisSpan.upper read
    change span.upper = span.upper + 1 at upper
    omega
  · have upper := congrArg AxisSpan.upper read
    change span.upper + 1 = span.upper at upper
    omega

private theorem mem_cofaces_iff_endpoint {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face) (neighbor : LatticeFace) :
    neighbor ∈ cofacesInCarrier bounds face (faceCarrier bounds face) ↔
      ∃ key, admissibleEndpoint bounds face key ∧ endpointNeighbor bounds face key = neighbor := by
  have nonempty := faceValid_nonempty _ _ good
  have length := List.length_pos_iff.mpr nonempty
  have width : face.length = (faceCarrier bounds face).1 := by unfold faceDimension at codim; omega
  constructor
  · intro member
    obtain ⟨higher, i, fits, erased, valid, rank, canonical⟩ :=
      (mem_cofacesInCarrier bounds face neighbor _ nonempty width).mp member
    have hlen : face.length = higher.length - 1 := by rw [← erased, List.length_eraseIdx_of_lt fits]
    have full : (faceCarrier bounds higher).1 = higher.length - 1 := by rw [rank, ← width, hlen]
    have candidate := erased ▸ fullFace_generated bounds higher valid (by omega) full i fits
    obtain ⟨axis, up, atAxis, rfl⟩ := coface_unit_rise_is_endpoint nonempty valid rise candidate
    have fits : axis < bounds.length := by
      cases up with
      | false => exact (faceValid_point _ _ good _ (faceHead_mem face nonempty)).length_eq ▸ atAxis
      | true => exact (faceValid_point _ _ good _ (faceLast_mem face nonempty)).length_eq ▸ atAxis
    exact ⟨(axis, up), ⟨faceSpans_length _ _ good ▸ fits, valid, rank⟩, canonical⟩
  · rintro ⟨⟨axis, up⟩, ⟨fits, valid, rank⟩, rfl⟩
    have bound : axis < bounds.length := faceSpans_length _ _ good ▸ fits
    have narrow : axis < (if up then face.getLastD [] else face.headD []).length := by
      cases up with
      | false => exact (faceValid_point _ _ good _ (faceHead_mem face nonempty)).length_eq.symm ▸ bound
      | true => exact (faceValid_point _ _ good _ (faceLast_mem face nonempty)).length_eq.symm ▸ bound
    apply List.mem_filterMap.mpr
    exact ⟨_, endpointCoface_candidate nonempty up narrow, by simp [endpointNeighbor, valid, rank]⟩

private theorem length_two_of_endpoints {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face) {a b : Nat × Bool}
    (different : a ≠ b) (both : ∀ key, admissibleEndpoint bounds face key ↔ key = a ∨ key = b) :
    (cofacesInCarrier bounds face (faceCarrier bounds face)).length = 2 := by
  let choices := [endpointNeighbor bounds face a, endpointNeighbor bounds face b]
  have noDup : choices.Nodup := by
    apply List.nodup_cons.mpr
    refine ⟨?_, by simp⟩
    intro occurs
    exact different (endpointNeighbor_injective good ((both a).mpr (Or.inl rfl)) ((both b).mpr (Or.inr rfl))
      (List.mem_singleton.mp occurs))
  have same (n : LatticeFace) : n ∈ cofacesInCarrier bounds face (faceCarrier bounds face) ↔ n ∈ choices := by
    rw [mem_cofaces_iff_endpoint good codim rise]
    simp only [both]
    constructor
    · rintro ⟨k, rfl | rfl, rfl⟩ <;> simp [choices]
    · intro listed
      rcases (show n = _ ∨ n = _ by simpa [choices] using listed) with rfl | rfl
      · exact ⟨a, Or.inl rfl, rfl⟩
      · exact ⟨b, Or.inr rfl, rfl⟩
  have nonempty := faceValid_nonempty _ _ good
  exact ((List.perm_ext_iff_of_nodup (cofacesInCarrier_nodup _ _ nonempty _) noDup).mpr same).length_eq

private theorem axis_permitted_of_noWall {span : AxisSpan} (limits : span.Valid) (fixed : span.lower = span.upper)
    (clear : span.wall = false) (up : Bool) : (if up then span.upper < 2*span.middle else 0 < span.lower) := by
  simp only [AxisSpan.wall, Bool.or_eq_false_iff, beq_eq_false_iff_ne] at clear
  obtain ⟨notLow, notHigh⟩ := clear
  have upper := limits.2.2.1
  cases up with
  | false => exact Nat.pos_of_ne_zero (fun eq => notLow (fixed.symm.trans eq))
  | true =>
    change span.upper < 2 * span.middle
    omega

theorem box_unitRise_cofaces_length {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face)
    (box : faceCarrier bounds face = (bounds.length, true)) :
    (cofacesInCarrier bounds face (faceCarrier bounds face)).length = 2 := by
  let axes := faceSpans bounds face
  have count : (stationaryAxes axes).length = 1 := by
    rw [stationaryAxes_length]
    have balance := stationary_axes_balance good
    rw [box] at codim
    change faceDimension face + 1 = bounds.length at codim
    change (axes.filter AxisSpan.stationary).length + _ = _ at balance
    omega
  obtain ⟨only, single⟩ := List.length_eq_one_iff.mp count
  have stay : axes.any AxisSpan.wall = false := (faceCarrier_eq_box_iff_noWall good).mp box
  have interior (axis : Nat) (fits : axis < axes.length) : (axes[axis]'fits).wall = false :=
    Bool.eq_false_iff.mpr (List.any_eq_false.mp stay _ (List.getElem_mem fits))
  have admissible (axis : Nat) (up : Bool) : admissibleEndpoint bounds face (axis, up) ↔ axis = only.val := by
    constructor
    · rintro ⟨fits, valid, _⟩
      have stationary := beq_iff_eq.mpr ((endpointCoface_valid_iff good axis fits up).mp valid).1
      let key : Fin axes.length := ⟨axis, fits⟩
      have included := (mem_stationaryAxes key).mpr stationary
      rw [single, List.mem_singleton] at included
      exact congrArg Fin.val included
    · rintro rfl
      have fits := only.isLt
      have stationary : (axes[only.val]'fits).stationary = true :=
        (mem_stationaryAxes only).mp (by rw [single]; simp)
      have fixed : (axes[only.val]'fits).lower = (axes[only.val]'fits).upper := beq_iff_eq.mp stationary
      have valid := (endpointCoface_valid_iff good only.val fits up).mpr
        ⟨fixed, axis_permitted_of_noWall (faceValid_spans _ _ good _ (List.getElem_mem fits)) fixed
          (interior only.val fits) up⟩
      have still := (endpointCoface_noWall good fits up valid).mpr fun i hi _ => interior i hi
      exact ⟨fits, valid, ((faceCarrier_eq_box_iff_noWall valid).mpr still).trans box.symm⟩
  apply length_two_of_endpoints good codim rise (a := (only.val, false)) (b := (only.val, true)) (by simp)
  rintro ⟨axis, up⟩
  cases up <;> simp [admissible]

private theorem axis_permitted_at_wall {span : AxisSpan} (limits : span.Valid) (wall : span.wall = true)
    (up : Bool) : (if up then span.upper < 2*span.middle else 0 < span.lower) ↔ up = (span.upper == 0) := by
  have fixed : span.lower = span.upper := beq_iff_eq.mp (AxisSpan.stationary_of_wall limits wall)
  have positive := limits.1
  simp only [AxisSpan.wall, Bool.or_eq_true, beq_iff_eq] at wall
  cases up with
  | false =>
    change 0 < span.lower ↔ false = (span.upper == 0)
    rw [eq_comm (a := false), beq_eq_false_iff_ne]
    omega
  | true =>
    change span.upper < 2*span.middle ↔ true = (span.upper == 0)
    rw [eq_comm (a := true), beq_iff_eq]
    omega

private theorem unitRise_boundary_axes {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face)
    {d : Nat} {sign : Bool} (carrier : faceCarrier bounds face = (d, sign)) (wall : d < bounds.length)
    {j : Nat} (hj : j < (faceSpans bounds face).length) (jRank : j ≤ d)
    (jWall : (faceSpans bounds face)[j].wall = true) :
    ∃ (k : Nat) (_hk : k < (faceSpans bounds face).length), j ≠ k ∧
      ∀ i (fits : i < (faceSpans bounds face).length),
        i ≤ d ∧ (faceSpans bounds face)[i].stationary = true ↔ i = j ∨ i = k := by
  let lower := (faceSpans bounds face).take (d+1)
  have count : (stationaryAxes lower).length = 2 := by
    rw [stationaryAxes_length]
    have balance := stationary_boundary_axes_balance good carrier wall
    rw [carrier] at codim
    change faceDimension face + 1 = d at codim
    change (lower.filter AxisSpan.stationary).length + _ = _ at balance
    omega
  have lowerWidth : lower.length = d+1 := by
    simp only [lower, List.length_take, faceSpans_length _ _ good, min_eq_left (Nat.succ_le_of_lt wall)]
  obtain ⟨a, rest, head, tail⟩ := List.length_eq_succ_iff.mp count
  obtain ⟨b, rfl⟩ := List.length_eq_one_iff.mp tail
  have diff : a.val ≠ b.val := by
    intro eq
    have distinct := stationaryAxes_nodup lower
    rw [← head] at distinct
    exact (List.nodup_cons.mp distinct).1 (List.mem_singleton.mpr (Fin.ext eq))
  have finiteRank (axis : Fin lower.length) : axis.val < d+1 := calc
    axis.val < lower.length := axis.isLt
    _ = d+1 := lowerWidth
  have finiteFits (axis : Fin lower.length) : axis.val < (faceSpans bounds face).length := by
    rw [faceSpans_length _ _ good]
    exact lt_of_lt_of_le (finiteRank axis) (Nat.succ_le_of_lt wall)
  have members (i : Nat) (fits : i < (faceSpans bounds face).length) :
      i ≤ d ∧ (faceSpans bounds face)[i].stationary = true ↔ i = a.val ∨ i = b.val := by
    constructor
    · rintro ⟨rank, fixed⟩
      let index : Fin lower.length := ⟨i, by rw [lowerWidth]; omega⟩
      have listed : index ∈ stationaryAxes lower := by
        apply (mem_stationaryAxes index).mpr
        change (lower[i]'index.isLt).stationary = true
        simpa only [lower, List.getElem_take] using fixed
      rw [← head, List.mem_cons, List.mem_singleton] at listed
      exact listed.imp (congrArg Fin.val) (congrArg Fin.val)
    · have present (c : Fin lower.length) (used : c ∈ stationaryAxes lower) :
          c.val ≤ d ∧ ((faceSpans bounds face)[c.val]'(finiteFits c)).stationary = true := by
        refine ⟨Nat.lt_succ_iff.mp (finiteRank c), ?_⟩
        have read := (mem_stationaryAxes c).mp used
        change lower[c.val].stationary = true at read
        simpa only [lower, List.getElem_take] using read
      rintro (rfl | rfl)
      · exact present a (by rw [← head]; simp)
      · exact present b (by rw [← head]; simp)
  have jFixed := AxisSpan.stationary_of_wall (faceValid_spans _ _ good _ (List.getElem_mem hj)) jWall
  rcases (members j hj).mp ⟨jRank, jFixed⟩ with eq | eq
  · refine ⟨b.val, finiteFits b, eq.symm ▸ diff, ?_⟩
    intro i fits
    simpa only [eq] using members i fits
  · refine ⟨a.val, finiteFits a, eq.symm ▸ diff.symm, ?_⟩
    intro i fits
    simpa only [eq, or_comm] using members i fits

theorem boundary_unitRise_cofaces_length {bounds : List Nat} {face : LatticeFace}
    (good : faceValid bounds face = true) (codim : faceDimension face + 1 = (faceCarrier bounds face).1)
    (rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face)
    {d : Nat} {sign : Bool} (carrier : faceCarrier bounds face = (d, sign)) (wall : d < bounds.length) :
    (cofacesInCarrier bounds face (faceCarrier bounds face)).length = 2 := by
  let axes := faceSpans bounds face
  obtain ⟨side, j, hj, jRank, jWall⟩ := boundary_axes_spec good carrier wall
  obtain ⟨k, hk, distinct, stationary⟩ := unitRise_boundary_axes good codim rise carrier wall hj jRank jWall
  let a := axes[j]'hj
  let b := axes[k]'hk
  have onlyWalls (i : Nat) (hi : i < axes.length) (onWall : (axes[i]'hi).wall = true) : i = j ∨ i = k := by
    have limits := faceValid_spans _ _ good _ (List.getElem_mem hi)
    have before : i ≤ d := by
      by_contra! after
      exact AxisSpan.wall_has_side _ limits onWall ((farthestSide_spec side).2 i hi after)
    exact (stationary i hi).mp ⟨before, AxisSpan.stationary_of_wall limits onWall⟩
  let retains (axis : Nat) := ∃ (i : Nat) (hi : i < axes.length), i ≠ axis ∧ (axes[i]'hi).wall = true
  have criteria (axis : Nat) (up : Bool) : admissibleEndpoint bounds face (axis, up) ↔
      ∃ (fits : axis < axes.length), (axis = j ∨ axis = k) ∧ retains axis ∧
        (if up then (axes[axis]'fits).upper < 2*(axes[axis]'fits).middle else 0 < (axes[axis]'fits).lower) := by
    constructor
    · rintro ⟨fits, valid, carries⟩
      obtain ⟨fixed, move⟩ := (endpointCoface_valid_iff good axis fits up).mp valid
      obtain ⟨before, keeps⟩ := (endpointCoface_same_boundary_iff good carrier wall fits up valid).mp (carries.trans carrier)
      exact ⟨fits, (stationary axis fits).mp ⟨before, beq_iff_eq.mpr fixed⟩, keeps, move⟩
    · rintro ⟨fits, candidate, keeps, move⟩
      obtain ⟨before, fixed⟩ := (stationary axis fits).mpr candidate
      have valid := (endpointCoface_valid_iff good axis fits up).mpr ⟨beq_iff_eq.mp fixed, move⟩
      have carries := (endpointCoface_same_boundary_iff good carrier wall fits up valid).mpr ⟨before, keeps⟩
      exact ⟨fits, valid, carries.trans carrier.symm⟩
  have keepsK : retains k := ⟨j, hj, distinct, jWall⟩
  have aLimits := faceValid_spans _ _ good a (List.getElem_mem hj)
  have bLimits := faceValid_spans _ _ good b (List.getElem_mem hk)
  by_cases kWall : b.wall = true
  · let aIn := a.upper == 0
    let bIn := b.upper == 0
    have keepsJ : retains j := ⟨k, hk, distinct.symm, kWall⟩
    apply length_two_of_endpoints good codim rise (a := (j, aIn)) (b := (k, bIn))
      (fun eq => distinct (congrArg Prod.fst eq))
    rintro ⟨axis, up⟩
    rw [criteria]
    constructor
    · rintro ⟨_, rfl | rfl, _, permitted⟩
      · exact Or.inl (Prod.ext rfl ((axis_permitted_at_wall aLimits jWall up).mp permitted))
      · exact Or.inr (Prod.ext rfl ((axis_permitted_at_wall bLimits kWall up).mp permitted))
    · intro selected
      rcases selected with eq | eq
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨hj, Or.inl rfl, keepsJ, (axis_permitted_at_wall aLimits jWall aIn).mpr rfl⟩
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj eq
        exact ⟨hk, Or.inr rfl, keepsK, (axis_permitted_at_wall bLimits kWall bIn).mpr rfl⟩
  · have noJ : ¬retains j := by
      rintro ⟨i, hi, different, onWall⟩
      rcases onlyWalls i hi onWall with eq | rfl
      · exact different eq
      · exact kWall onWall
    have fixed : b.lower = b.upper := beq_iff_eq.mp ((stationary k hk).mpr (Or.inr rfl)).2
    have choice (axis : Nat) (up : Bool) : admissibleEndpoint bounds face (axis, up) ↔ axis = k := by
      rw [criteria]
      constructor
      · rintro ⟨_, rfl | rfl, keep, _⟩
        · exact (noJ keep).elim
        · rfl
      · rintro rfl
        exact ⟨hk, Or.inr rfl, keepsK, axis_permitted_of_noWall bLimits fixed (Bool.eq_false_iff.mpr kWall) up⟩
    apply length_two_of_endpoints good codim rise (a := (k, false)) (b := (k, true)) (by simp)
    rintro ⟨axis, up⟩
    cases up <;> simp [choice]

end TFNP.Tucker
