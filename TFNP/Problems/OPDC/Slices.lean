import TFNP.Problems.OPDC

/-!
# Existence of fixed points on ordered slices

Assume there are no adjacent inward directions and no outward boundary
directions among fixed points of lower slices. Induction on the number of
free coordinates then gives a fixed point of each slice.
-/

namespace TFNP.OPDC

theorem interval_has_stay (direction : Nat → Direction) (last : Nat)
    (left : direction 0 ≠ .down) (right : direction last ≠ .up)
    (noOpposing : ∀ i < last, direction i = .up → direction (i + 1) ≠ .down) :
    ∃ i ≤ last, direction i = .stay := by
  by_contra absent
  have noStay (i : Nat) (fits : i ≤ last) : direction i ≠ .stay :=
    fun h => absent ⟨i, fits, h⟩
  have up (i : Nat) (fits : i ≤ last) : direction i = .up := by
    induction i with
    | zero => cases eq : direction 0 <;> simp_all [noStay 0 fits]
    | succ i ih =>
      have before := ih (Nat.le_of_succ_le fits)
      have notDown := noOpposing i fits before
      cases eq : direction (i + 1) with
      | stay => exact False.elim (noStay _ fits eq)
      | down => exact False.elim (notDown eq)
      | up => rfl
  exact right (up last le_rfl)

theorem interval_directions_toward (direction : Nat → Direction) (last root : Nat) (rootFits : root ≤ last)
    (left : direction 0 ≠ .down) (right : direction last ≠ .up)
    (noOpposing : ∀ i < last, direction i = .up → direction (i + 1) ≠ .down)
    (unique : ∀ i ≤ last, direction i = .stay → i = root) :
    (∀ i < root, direction i = .up) ∧ (∀ i ≤ last, root < i → direction i = .down) := by
  have direction_up (i : Nat) (notStay : direction i ≠ .stay) (notDown : direction i ≠ .down) :
      direction i = .up := by cases h : direction i <;> simp_all
  have direction_down (i : Nat) (notStay : direction i ≠ .stay) (notUp : direction i ≠ .up) :
      direction i = .down := by cases h : direction i <;> simp_all
  constructor
  · intro i below
    induction i with
    | zero => exact direction_up 0 (fun h => (Nat.ne_of_lt below) (unique 0 (by omega) h)) left
    | succ i ih =>
      have before := ih (by omega)
      exact direction_up (i + 1) (fun h => (Nat.ne_of_lt below) (unique _ (by omega) h))
        (noOpposing i (by omega) before)
  · have down (distance : Nat) (i : Nat) (fits : i ≤ last) (above : root < i) (rank : last - i = distance) :
        direction i = .down := by
      induction distance generalizing i with
      | zero =>
        have endHere : i = last := by omega
        exact direction_down i (fun h => (Nat.ne_of_gt above) (unique _ fits h)) (endHere.symm ▸ right)
      | succ distance ih =>
        have neighbor := ih (i + 1) (by omega) (by omega) (by omega)
        exact direction_down i (fun h => (Nat.ne_of_gt above) (unique _ fits h))
          (fun up => noOpposing i (by omega) up neighbor)
    exact fun i fits above => down (last - i) i fits above rfl

section Grid

variable {n : Nat} (bound : Fin n → Nat)

abbrev Point := (axis : Fin n) → Fin (bound axis + 1)

variable (directions : Point bound → Fin n → Direction)

def FixedBelow (i : Nat) (p : Point bound) : Prop :=
  ∀ j : Fin n, j.val < i → directions p j = .stay

def SameSuffix (i : Nat) (p q : Point bound) : Prop :=
  ∀ j : Fin n, i ≤ j.val → p j = q j

variable {bound directions}

private def replaceAxis (p : Point bound) (axis : Fin n) (coordinate : Fin (bound axis + 1)) : Point bound :=
  fun j => if h : j = axis then h.symm ▸ coordinate else p j

private theorem replaceAxis_eq (p : Point bound) (axis : Fin n) (coordinate : Fin (bound axis + 1)) :
    replaceAxis p axis coordinate axis = coordinate := by simp [replaceAxis]

private theorem replaceAxis_ne (p : Point bound) (axis j : Fin n) (coordinate : Fin (bound axis + 1)) (h : j ≠ axis) :
    replaceAxis p axis coordinate j = p j := by simp [replaceAxis, h]

theorem slice_has_fixpoint
    (noLower : ∀ (axis : Fin n) (p : Point bound), FixedBelow bound directions axis.val p →
      (p axis).val = 0 → directions p axis ≠ .down)
    (noUpper : ∀ (axis : Fin n) (p : Point bound), FixedBelow bound directions axis.val p →
      (p axis).val = bound axis → directions p axis ≠ .up)
    (noOpposing : ∀ (axis : Fin n) (p q : Point bound),
      FixedBelow bound directions axis.val p → FixedBelow bound directions axis.val q →
      SameSuffix bound (axis.val + 1) p q → (q axis).val = (p axis).val + 1 →
      directions p axis = .up → directions q axis ≠ .down)
    (i : Nat) (fits : i ≤ n) (slice : Point bound) :
    ∃ p : Point bound, FixedBelow bound directions i p ∧ SameSuffix bound i p slice := by
  classical
  induction i generalizing slice with
  | zero => exact ⟨slice, fun _ h => False.elim (Nat.not_lt_zero _ h), fun _ _ => rfl⟩
  | succ i ih =>
    let axis : Fin n := ⟨i, fits⟩
    have lower (coordinate : Fin (bound axis + 1)) :
        ∃ p : Point bound, FixedBelow bound directions i p ∧
          SameSuffix bound i p (replaceAxis slice axis coordinate) :=
      ih (Nat.le_of_succ_le fits) _
    choose p hp hs using lower
    have coordinate (j : Fin (bound axis + 1)) : p j axis = j :=
      (hs j axis le_rfl).trans (replaceAxis_eq slice axis j)
    have suffix (j : Fin (bound axis + 1)) : SameSuffix bound (i + 1) (p j) slice := by
      intro k after
      apply (hs j k (by omega)).trans
      exact replaceAxis_ne slice axis k j (by intro eq; subst k; exact Nat.not_succ_le_self i after)
    let direction (j : Nat) : Direction :=
      if h : j ≤ bound axis then directions (p ⟨j, Nat.lt_succ_of_le h⟩) axis else .stay
    have atLower : direction 0 ≠ .down := by
      have edge := noLower axis (p ⟨0, Nat.succ_pos _⟩) (hp _) (congrArg Fin.val (coordinate _))
      simpa [direction] using edge
    have atUpper : direction (bound axis) ≠ .up := by
      have edge := noUpper axis (p ⟨bound axis, Nat.lt_succ_self _⟩) (hp _)
        (congrArg Fin.val (coordinate _))
      simpa [direction] using edge
    have adjacent (j : Nat) (jFit : j < bound axis) : direction j = .up → direction (j + 1) ≠ .down := by
      let first : Fin (bound axis + 1) := ⟨j, Nat.lt_trans jFit (Nat.lt_succ_self _)⟩
      let second : Fin (bound axis + 1) := ⟨j + 1, Nat.succ_lt_succ jFit⟩
      have tail : SameSuffix bound (axis.val + 1) (p first) (p second) :=
        fun j after => (suffix first j after).trans (suffix second j after).symm
      have edge : (p second axis).val = (p first axis).val + 1 := by rw [coordinate, coordinate]
      simpa [direction, jFit.le, Nat.succ_le_of_lt jFit, first, second] using
        noOpposing axis _ _ (hp first) (hp second) tail edge
    obtain ⟨j, jFit, found⟩ := interval_has_stay direction (bound axis) atLower atUpper adjacent
    let witness := p ⟨j, Nat.lt_succ_of_le jFit⟩
    have lastAxis : directions witness axis = .stay := by simpa [direction, jFit, witness] using found
    refine ⟨witness, ?_, suffix _⟩
    intro k free
    by_cases prev : k.val < i
    · exact hp _ _ prev
    · have eq : k = axis := Fin.ext (by change k.val = i; omega)
      simpa [eq] using lastAxis

theorem slice_has_unique_fixpoint
    (noLower : ∀ (axis : Fin n) (p : Point bound), FixedBelow bound directions axis.val p →
      (p axis).val = 0 → directions p axis ≠ .down)
    (noUpper : ∀ (axis : Fin n) (p : Point bound), FixedBelow bound directions axis.val p →
      (p axis).val = bound axis → directions p axis ≠ .up)
    (noOpposing : ∀ (axis : Fin n) (p q : Point bound),
      FixedBelow bound directions axis.val p → FixedBelow bound directions axis.val q →
      SameSuffix bound (axis.val + 1) p q → (q axis).val = (p axis).val + 1 →
      directions p axis = .up → directions q axis ≠ .down)
    (noDuplicates : ∀ (i : Nat), i ≤ n → ∀ (p q : Point bound), FixedBelow bound directions i p →
      FixedBelow bound directions i q → SameSuffix bound i p q → p = q)
    (i : Nat) (fits : i ≤ n) (slice : Point bound) :
    ∃! p : Point bound, FixedBelow bound directions i p ∧ SameSuffix bound i p slice := by
  obtain ⟨p, fixed, agrees⟩ := slice_has_fixpoint noLower noUpper noOpposing i fits slice
  refine ⟨p, ⟨fixed, agrees⟩, ?_⟩
  intro q h
  exact noDuplicates i fits q p h.1 fixed (fun j hj => (h.2 j hj).trans (agrees j hj).symm)

end Grid

end TFNP.OPDC
