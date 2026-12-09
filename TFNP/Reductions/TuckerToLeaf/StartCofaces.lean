import TFNP.Reductions.TuckerToLeaf.ReciprocalEdges

/-! # The unique coface of the distinguished vertex -/

namespace TFNP.Tucker

private theorem pairedFace_valid (bounds p q : List Nat) (pWidth : p.length = bounds.length)
    (qWidth : q.length = bounds.length) (different : p ≠ q)
    (spans : ∀ a ∈ axisSpans bounds p q, a.Valid) : faceValid bounds [p,q] = true := by
  have lengths : (axisSpans bounds p q).length = bounds.length := by
    simp only [axisSpans, List.length_zipWith, List.length_zip, pWidth, qWidth, min_self]
  have check (i : Nat) (hi : i < bounds.length) :
      (⟨p[i]'(pWidth.symm ▸ hi), q[i]'(qWidth.symm ▸ hi), bounds[i]⟩ : AxisSpan).Valid := by
    have eq : (axisSpans bounds p q)[i]'(lengths ▸ hi) =
        ⟨p[i]'(pWidth.symm ▸ hi), q[i]'(qWidth.symm ▸ hi), bounds[i]⟩ := by
      simp only [axisSpans, List.getElem_zipWith, List.getElem_zip]
    rw [← eq]
    exact spans _ (List.getElem_mem (lengths ▸ hi))
  apply faceValid_of_parts _ _ (by simp)
  · apply List.isChain_cons_cons.mpr
    refine ⟨⟨List.forall₂_of_length_eq_of_get (pWidth.trans qWidth.symm) (fun i hp _ => (check i (pWidth ▸ hp)).2.1),
      different⟩, List.IsChain.singleton _⟩
  · intro a ha
    rcases (show a = p ∨ a = q by simpa using ha) with rfl | rfl
    · exact List.forall₂_of_length_eq_of_get pWidth (fun i _ hi =>
        ((check i hi).2.1).trans (check i hi).2.2.1)
    · exact List.forall₂_of_length_eq_of_get qWidth (fun i _ hi => (check i hi).2.2.1)
  · exact spans

private def middleSpans (axes : List Nat) : List AxisSpan := axes.map fun a => ⟨a, a, a⟩

private theorem axisSpans_middles (axes : List Nat) : axisSpans axes axes axes = middleSpans axes := by
  induction axes with
  | nil => rfl
  | cons a rest ih => exact congrArg (AxisSpan.mk a a a :: ·) ih

private theorem middle_valid (axes : List Nat) (positive : ∀ a ∈ axes, 0 < a) : ∀ s ∈ middleSpans axes, s.Valid := by
  intro s hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  exact ⟨positive a ha, Nat.le_refl _, (by change a ≤ 2 * a; omega), Nat.le_succ _⟩

private theorem middle_side_none (axes : List Nat) : farthestSide (middleSpans axes) = none := by
  apply (farthestSide_none _).mpr
  intro a ha
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp ha
  simp [AxisSpan.side]

private theorem middle_noWalls (axes : List Nat) (positive : ∀ a ∈ axes, 0 < a) :
    (middleSpans axes).any AxisSpan.wall = false := by
  apply List.any_eq_false.mpr
  intro s hs
  obtain ⟨a, ha, rfl⟩ := List.mem_map.mp hs
  have pos := positive a ha
  have ne : a ≠ 2*a := by omega
  simp [AxisSpan.wall, pos.ne', ne]

private def adjacentMiddles (axes : List Nat) (axis : Nat) (up : Bool) : List AxisSpan :=
  if up then axisSpans axes axes (axes.modify axis (· + 1))
  else axisSpans axes (axes.modify axis (· - 1)) axes

private theorem adjacentMiddles_facts (axes : List Nat) (positive : ∀ b ∈ axes, 0 < b)
    (i : Nat) (fits : i < axes.length) (up : Bool) :
    farthestSide (adjacentMiddles axes i up) = some (i, up) ∧
      (∀ s ∈ adjacentMiddles axes i up, s.Valid) := by
  induction axes generalizing i with
  | nil => simp at fits
  | cons a rest ih =>
    have pos := positive a (by simp)
    have tailPos : ∀ b ∈ rest, 0 < b := fun b h => positive b (by simp [h])
    cases i with
    | zero =>
      have prev : a - 1 < a := by omega
      have hi : a + 1 ≤ 2 * a := by omega
      have lowerValid : (AxisSpan.mk (a-1) a a).Valid := by
        refine ⟨pos, Nat.sub_le _ _, (by change a ≤ 2*a; omega), ?_⟩
        change a ≤ a - 1 + 1
        omega
      have upperValid : (AxisSpan.mk a (a+1) a).Valid := ⟨pos, Nat.le_succ _, hi, le_rfl⟩
      cases up with
      | false =>
        change farthestSide (⟨a - 1, a, a⟩ :: axisSpans rest rest rest) = some (0,false) ∧
          ∀ s ∈ ⟨a - 1, a, a⟩ :: axisSpans rest rest rest, s.Valid
        rw [axisSpans_middles]
        simp [farthestSide, middle_side_none, AxisSpan.side, prev, lowerValid]
        exact middle_valid rest tailPos
      | true =>
        change farthestSide (⟨a, a+1, a⟩ :: axisSpans rest rest rest) = some (0,true) ∧
          ∀ s ∈ ⟨a, a+1, a⟩ :: axisSpans rest rest rest, s.Valid
        rw [axisSpans_middles]
        simp [farthestSide, middle_side_none, AxisSpan.side, upperValid]
        exact middle_valid rest tailPos
    | succ i =>
      obtain ⟨sign, good⟩ := ih tailPos i (by simpa using fits)
      have head : (AxisSpan.mk a a a).Valid := ⟨pos, le_rfl, by change a ≤ 2 * a; omega, Nat.le_succ _⟩
      have split : adjacentMiddles (a :: rest) (i+1) up = ⟨a,a,a⟩ :: adjacentMiddles rest i up := by
        cases up <;> rfl
      rw [split]
      simp [farthestSide, sign, head]
      exact good

private theorem changeMid_distinct (axes : List Nat) (positive : ∀ b ∈ axes, 0 < b)
    (i : Nat) (fits : i < axes.length) (up : Bool) :
    axes.modify i (if up then (·+1) else (·-1)) ≠ axes := by
  intro same
  have modified : (axes.modify i (if up then (·+1) else (·-1)))[i]'(by simpa using fits) = axes[i] := by
    apply getElem_congr_coll same
  rw [List.getElem_modify_eq] at modified
  have p := positive axes[i] (List.getElem_mem fits)
  cases up
  · change axes[i] - 1 = axes[i] at modified
    omega
  · change axes[i] + 1 = axes[i] at modified
    omega

private theorem startTail_coface (b : Nat) (axes : List Nat) (pos : 0 < b) (positive : ∀ a ∈ axes, 0 < a)
    (i : Nat) (hi : i < axes.length) (up : Bool) :
    let start := 2*b :: axes
    let changed := 2*b :: axes.modify i (if up then (·+1) else (·-1))
    let face := if up then [start, changed] else [changed, start]
    faceValid (b :: axes) face = true ∧ faceCarrier (b :: axes) face = (i+1, up) := by
  obtain ⟨sign, good⟩ := adjacentMiddles_facts axes positive i hi up
  have wall : (AxisSpan.mk (2*b) (2*b) b).Valid := ⟨pos, le_rfl, le_rfl, Nat.le_succ _⟩
  have distinct := changeMid_distinct axes positive i hi up
  have spans : faceSpans (b :: axes)
      (if up then [2*b :: axes, 2*b :: axes.modify i (if up then (·+1) else (·-1))]
        else [2*b :: axes.modify i (if up then (·+1) else (·-1)), 2*b :: axes]) =
      ⟨2*b, 2*b, b⟩ :: adjacentMiddles axes i up := by cases up <;> rfl
  have allGood : ∀ s ∈ ⟨2*b, 2*b, b⟩ :: adjacentMiddles axes i up, s.Valid := by
    intro s hs
    rcases List.mem_cons.mp hs with rfl | tail
    · exact wall
    · exact good s tail
  refine ⟨?_, ?_⟩
  · rw [← spans] at allGood
    cases up
    · exact pairedFace_valid (b :: axes) (2*b :: axes.modify i (·-1)) (2*b :: axes) (by simp) rfl
        (fun eq => distinct (List.cons.inj eq).2) allGood
    · exact pairedFace_valid (b :: axes) (2*b :: axes) (2*b :: axes.modify i (·+1)) rfl (by simp)
        (fun eq => distinct (List.cons.inj eq).2.symm) allGood
  · simp [faceCarrier, spans, boundaryCarrier, AxisSpan.wall, farthestSide, sign]

private theorem firstAxis_coface (b lo hi : Nat) (axes : List Nat) (pos : 0 < b)
    (positive : ∀ a ∈ axes, 0 < a) (succ : hi = lo + 1) (fits : hi ≤ 2*b) :
    faceValid (b :: axes) [lo :: axes, hi :: axes] = true ∧
      faceCarrier (b :: axes) [lo :: axes, hi :: axes] = ((b :: axes).length, true) := by
  have spans : faceSpans (b :: axes) [lo :: axes, hi :: axes] = ⟨lo, hi, b⟩ :: middleSpans axes :=
    congrArg (AxisSpan.mk lo hi b :: ·) (axisSpans_middles axes)
  have validHead : (AxisSpan.mk lo hi b).Valid := ⟨pos, (by change lo ≤ hi; omega), fits, succ.le⟩
  have different : lo :: axes ≠ hi :: axes := by intro eq; have := (List.cons.inj eq).1; omega
  refine ⟨pairedFace_valid _ _ _ rfl rfl different ?_, ?_⟩
  · change ∀ s ∈ faceSpans (b :: axes) [lo :: axes, hi :: axes], s.Valid
    rw [spans]
    intro s hs
    rcases List.mem_cons.mp hs with rfl | mem
    · exact validHead
    · exact middle_valid axes positive s mem
  · have left : hi ≠ 0 := by omega
    have right : lo ≠ 2*b := by omega
    simp [faceCarrier, spans, boundaryCarrier, AxisSpan.wall, left, right, middle_noWalls axes positive]

private theorem exceeding_firstAxis (b : Nat) (axes : List Nat) :
    faceValid (b :: axes) [2*b :: axes, (2*b+1) :: axes] ≠ true := by
  intro good
  have fits := faceValid_point _ _ good ((2*b+1) :: axes) (by simp)
  have bad := fits.get (i := 0) (by simp) (by simp)
  change 2*b+1 ≤ 2*b at bad
  omega

private theorem repeated_face_invalid (b : Nat) : faceValid [b] [[0], [0]] ≠ true := by
  intro good
  have step := (List.isChain_cons_cons.mp (faceValid_ordered [b] _ good)).1
  exact step.2 rfl

private def keepCoface (bounds : List Nat) (carrier : Nat × Bool) (face : LatticeFace) : Option LatticeFace :=
  if faceValid bounds face && faceCarrier bounds face == carrier then some (canonicalFace bounds face) else none

private theorem tailCofaces_length (b : Nat) (r : Nat) (rest : List Nat) (pos : 0 < b)
    (positive : ∀ a ∈ r :: rest, 0 < a) (wanted up : Bool) :
    ((List.range (r :: rest).length).filterMap (fun i =>
      let axes := r :: rest
      let start := 2*b :: axes
      let changed := 2*b :: axes.modify i (if up then (·+1) else (·-1))
      keepCoface (b :: axes) (1, wanted) (if up then [start, changed] else [changed, start]))).length =
      if wanted = up then 1 else 0 := by
  rw [List.length_filterMap_eq_countP]
  have reduce : (List.range (r :: rest).length).countP (fun i =>
      let axes := r :: rest
      let start := 2*b :: axes
      let changed := 2*b :: axes.modify i (if up then (·+1) else (·-1))
      (keepCoface (b :: axes) (1, wanted) (if up then [start, changed] else [changed, start])).isSome) =
      (List.range (r :: rest).length).countP (fun i => (i == 0) && (up == wanted)) := by
    apply List.countP_congr
    intro i hi
    have both := startTail_coface b (r :: rest) pos positive i (List.mem_range.mp hi) up
    change (if faceValid (b :: r :: rest) _ && faceCarrier (b :: r :: rest) _ == (1, wanted)
        then some _ else (none : Option LatticeFace)).isSome = true ↔ _
    simp only [both.1, both.2, Bool.true_and, beq_iff_eq, Prod.mk.injEq,
      Bool.and_eq_true, Option.isSome_iff_ne_none]
    split <;> simp_all
  rw [reduce]
  cases wanted <;> cases up <;> simp [List.range_succ_eq_map, List.countP_map]

theorem start_boundary_cofaces_length (b r : Nat) (rest : List Nat) (pos : 0 < b)
    (positive : ∀ a ∈ r :: rest, 0 < a) (wanted : Bool) :
    (cofacesInCarrier (b :: r :: rest) (startFace (b :: r :: rest)) (1, wanted)).length = 1 := by
  let axes := r :: rest
  have first : faceCarrier (b :: axes) [(2*b-1) :: axes, 2*b :: axes] = ((b :: axes).length, true) :=
    (firstAxis_coface b (2*b-1) (2*b) axes pos positive (by omega) le_rfl).2
  have left : keepCoface (b :: axes) (1, wanted) [(2*b-1) :: axes, 2*b :: axes] = none := by
    simp [keepCoface, first, axes]
  have right : keepCoface (b :: axes) (1, wanted) [2*b :: axes, (2*b+1) :: axes] = none := by
    simp [keepCoface, exceeding_firstAxis b axes]
  have lower := tailCofaces_length b r rest pos positive wanted false
  have upper := tailCofaces_length b r rest pos positive wanted true
  change ((unitCofaceCandidates [2*b :: axes]).filterMap (fun (face, _) => keepCoface (b :: axes) (1, wanted) face)).length = 1
  rw [unitCofaceCandidates_singleton, List.filterMap_append, List.length_append]
  simp only [List.length_cons, List.range_succ_eq_map, List.modify_zero_cons, List.modify_succ_cons,
    List.filterMap_cons, List.filterMap_map, Function.comp_def, left, right]
  have lowerEq : ((List.range axes.length).filterMap fun i =>
      keepCoface (b :: axes) (1, wanted) [2*b :: axes.modify i (·-1), 2*b :: axes]).length =
      (if wanted = false then 1 else 0) := lower
  have upperEq : ((List.range axes.length).filterMap fun i =>
      keepCoface (b :: axes) (1, wanted) [2*b :: axes, 2*b :: axes.modify i (·+1)]).length =
      (if wanted = true then 1 else 0) := upper
  rw [lowerEq, upperEq]
  cases wanted <;> rfl

theorem start_top_cofaces_length (b : Nat) (pos : 0 < b) (wanted : Bool) :
    (cofacesInCarrier [b] (if wanted then startFace [b] else reflectFace [b] (startFace [b])) (1, true)).length = 1 := by
  have high := firstAxis_coface b (2*b-1) (2*b) [] pos (by simp) (by omega) le_rfl
  have low := firstAxis_coface b 0 1 [] pos (by simp) rfl (by omega)
  have reflected : reflectFace [b] (startFace [b]) = [[0]] := by simp [reflectFace, reflectPoint, startFace]
  cases wanted with
  | false =>
    change (cofacesInCarrier [b] (reflectFace [b] (startFace [b])) (1,true)).length = 1
    rw [reflected]
    simp [cofacesInCarrier, unitCofaceCandidates_singleton, show List.range 1 = [0] from rfl,
      repeated_face_invalid b, low.1, low.2]
  | true =>
    change (cofacesInCarrier [b] [[2*b]] (1,true)).length = 1
    simp [cofacesInCarrier, unitCofaceCandidates_singleton, show List.range 1 = [0] from rfl,
      exceeding_firstAxis b [], high.1, high.2]

theorem incidentFaces_start_length {x : Instance} (valid : x.valid .grid = true) :
    (incidentFaces (x, startFace x.bounds)).length = 1 := by
  let face := startFace x.bounds
  have good := startFace_valid x.bounds (validGrid_nonempty valid) (validGrid_positive valid)
  have rank := startFace_carrier x.bounds (validGrid_nonempty valid) (validGrid_positive valid)
  have length : face.length = 1 := by
    rcases hb : x.bounds with _ | ⟨b, rest⟩
    · exact (validGrid_nonempty valid hb).elim
    · simp [face, hb, startFace]
  have dim : faceDimension face = 0 := by simp [faceDimension, length]
  have sign : ∃ wanted, faceSign x face = some wanted := by
    have size : (faceLabels x face).length = 1 := by simp [faceSignedVertices_length, length]
    obtain ⟨label, eq⟩ := List.length_eq_one_iff.mp size
    refine ⟨label.2, ?_⟩
    change alternatingSign (faceLabels x face) = some label.2
    rw [eq]
    simp [alternatingSign, alternatingLabels, alternatingFrom]
  obtain ⟨wanted, sign⟩ := sign
  change (incidentFaces (x, face)).length = 1
  simp only [incidentFaces, show faceValid x.bounds face = true from good, show faceCarrier x.bounds face = _ from rank,
    Bool.and_true, ↓reduceIte]
  have down : downwardFaces x.bounds face (0, true) (faceSignedVertices (x, face)) = [] := by simp [downwardFaces, dim, length]
  rw [down, List.nil_append]
  have advance : 0 < x.bounds.length := List.length_pos_iff.mpr (validGrid_nonempty valid)
  simp only [upwardFaces, sign, dim, Nat.zero_add, beq_self_eq_true, Nat.reduceBEq,
    Bool.false_and, Bool.true_and, advance, decide_true, Bool.false_eq_true, ↓reduceIte]
  cases bounds : x.bounds with
  | nil => simp [bounds] at advance
  | cons b tail =>
    have pos := validGrid_positive valid b (by simp [bounds])
    have all : ∀ a ∈ tail, 0 < a := fun a ha => validGrid_positive valid a (by simp [bounds, ha])
    cases tail with
    | nil => simpa [bounds, face] using start_top_cofaces_length b pos wanted
    | cons r rest => simpa [bounds, face] using start_boundary_cofaces_length b r rest pos all wanted

theorem carrier_zero_eq_start {x : Instance} (valid : x.valid .grid = true) {face : LatticeFace}
    (good : faceValid x.bounds face = true) (rank : faceCarrier x.bounds face = (0, true)) :
    face = startFace x.bounds := by
  have dim := faceCarrier_dim_ge _ _ good
  rw [rank] at dim
  have nonempty := List.length_pos_iff.mpr (faceValid_nonempty _ _ good)
  have count : face.length = 1 := by unfold faceDimension at dim; omega
  obtain ⟨p, rfl⟩ := List.length_eq_one_iff.mp count
  have width := (faceValid_point x.bounds [p] good p (by simp)).length_eq
  have pos := validGrid_positive valid
  have wall : (faceCarrier x.bounds [p]).1 < x.bounds.length := by
    rw [rank]
    exact List.length_pos_iff.mpr (validGrid_nonempty valid)
  cases eqB : boundaryCarrier (faceSpans x.bounds [p]) with
  | none => exact ((faceCarrier_nonempty_boundary good).mpr wall eqB).elim
  | some both =>
    have rank' : both = (0, true) := by simpa [faceCarrier, eqB] using rank
    have far : farthestSide (faceSpans x.bounds [p]) = some (0,true) := by
      unfold boundaryCarrier at eqB
      split at eqB
      · rwa [rank'] at eqB
      · contradiction
    obtain ⟨⟨_, firstSign⟩, later⟩ := farthestSide_spec far
    have axis0 : 0 < x.bounds.length := List.length_pos_iff.mpr (validGrid_nonempty valid)
    have zeroSign : (AxisSpan.mk (p[0]'(width.symm ▸ axis0)) (p[0]'(width.symm ▸ axis0)) x.bounds[0]).side = some true := by
      rwa [faceSpans_at x.bounds [p] good 0 axis0] at firstSign
    have middleAt (i : Nat) (hi : i < x.bounds.length) (laterAxis : 0 < i) : p[i]'(width.symm ▸ hi) = x.bounds[i] := by
      have absent := later i (faceSpans_length _ _ good ▸ hi) laterAxis
      rw [faceSpans_at x.bounds [p] good i hi] at absent
      change (AxisSpan.mk (p[i]'(width.symm ▸ hi)) (p[i]'(width.symm ▸ hi)) x.bounds[i]).side = none at absent
      simp only [AxisSpan.side] at absent
      split at absent <;> try contradiction
      split at absent <;> try contradiction
      omega
    have pointWall := facePoint_refinedBoundary x.bounds [p] good wall p (by simp)
    obtain ⟨⟨v, b⟩, member, boundary⟩ := List.any_eq_true.mp pointWall
    obtain ⟨i, hi, eq⟩ := List.mem_iff_getElem.mp member
    have inside : i < x.bounds.length := by simpa [List.length_zip, width] using hi
    have eqV : p[i]'(width.symm ▸ inside) = v := by simpa only [List.getElem_zip] using congrArg Prod.fst eq
    have eqBound : x.bounds[i] = b := by simpa only [List.getElem_zip] using congrArg Prod.snd eq
    change (v == 0 || v == 2*b) = true at boundary
    simp only [Bool.or_eq_true, beq_iff_eq] at boundary
    have index : i = 0 := by
      by_contra! other
      have center := middleAt i inside (by omega)
      have positive := pos x.bounds[i] (List.getElem_mem inside)
      omega
    subst i
    have zeroGt : x.bounds[0] < p[0]'(width.symm ▸ axis0) := by
      unfold AxisSpan.side at zeroSign
      split at zeroSign <;> try contradiction
      split at zeroSign <;> try contradiction
      assumption
    have atHigh : p[0]'(width.symm ▸ axis0) = 2*x.bounds[0] := by omega
    rcases eqAxes : x.bounds with _ | ⟨head, tail⟩
    · simp [eqAxes] at axis0
    · change [p] = [2 * head :: tail]
      congr 1
      apply List.ext_getElem
      · simpa only [eqAxes, List.length_cons] using width
      · intro i hp hh
        cases i with
        | zero => simpa [eqAxes] using atHigh
        | succ i =>
          have same := middleAt (i+1) (width ▸ hp) (Nat.succ_pos _)
          simpa [eqAxes] using same

end TFNP.Tucker
