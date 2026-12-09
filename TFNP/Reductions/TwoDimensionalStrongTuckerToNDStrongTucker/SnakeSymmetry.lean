import TFNP.Reductions.EndOfLineToStrongSperner.FoldAxisGeometry

/-!
# Antipodal symmetry of the three-strand fold

The same snake geometry used for sign-covering Sperner witnesses also
preserves antipodality when the old axis ends at three times the chunk
width. The new direction reverses under reflection and the two decoded
positions add to the old axis endpoint.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §4.2 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011#page=14).
-/

namespace TFNP.PlanarPath

def snakeReflection (s : Nat) (p : GridPoint) : GridPoint := ⟨s + 2 - p.x, 7 - p.y⟩

private theorem reflected_test (s x n : Nat) (inside : x ≤ s + 2) (fits : n ≤ s + 2) :
    (s + 2 - x == n) = (x == s + 2 - n) := by
  by_cases same : x = s + 2 - n
  · have lhs : s + 2 - x = n := by omega
    rw [lhs, same, beq_self_eq_true, beq_self_eq_true]
  · have lhs : s + 2 - x ≠ n := by omega
    simp [lhs, same]

theorem snakeCap_reflect (s : Nat) (p : GridPoint) (hx : p.x ≤ s + 2) (hy : p.y ≤ 7) :
    snakeCap s (snakeReflection s p) = snakeCap s p := by
  rcases p with ⟨x, y⟩
  change x ≤ s + 2 at hx
  change y ≤ 7 at hy
  have test0 := reflected_test s x 0 hx (Nat.zero_le _)
  have testRight := reflected_test s x (s + 2) hx le_rfl
  simp only [Nat.sub_zero, Nat.sub_self] at test0 testRight
  interval_cases y <;> simp [snakeCap, snakeReflection, test0, testRight, Bool.or_comm]

theorem snakeDirection_reflect (s : Nat) (p : GridPoint) (side : 3 ≤ s) (hx : p.x ≤ s + 2) (hy : p.y ≤ 7) :
    snakeDirection s (snakeReflection s p) = !(snakeDirection s p) := by
  rcases p with ⟨x, y⟩
  change x ≤ s + 2 at hx
  change y ≤ 7 at hy
  have test0 := reflected_test s x 0 hx (Nat.zero_le _)
  have test1 := reflected_test s x 1 hx (by omega)
  have testPenultimate := reflected_test s x (s + 1) hx (by omega)
  have testRight := reflected_test s x (s + 2) hx le_rfl
  rw [show s + 2 - 1 = s + 1 by omega] at test1
  rw [show s + 2 - (s + 1) = 1 by omega] at testPenultimate
  simp only [Nat.sub_zero, Nat.sub_self] at test0 testRight
  have casesX : x = 0 ∨ x = 1 ∨ (2 ≤ x ∧ x ≤ s) ∨ x = s + 1 ∨ x = s + 2 := by omega
  rcases casesX with h | h | ⟨low, high⟩ | h | h <;>
    interval_cases y <;>
    simp (disch := omega) [snakeDirection, snakeReflection, *]
  all_goals
    first
    | omega
    | have zero : x ≠ 0 := by omega
      have one : x ≠ 1 := by omega
      have right : x ≠ s + 2 := by omega
      have penultimate : x ≠ s + 1 := by omega
      simp [zero, one, right, penultimate]

theorem snakeDecode_reflect (s : Nat) (p : GridPoint) (side : 3 ≤ s) (hx : p.x ≤ s + 2) (hy : p.y ≤ 7) :
    snakeDecode s (snakeReflection s p) + snakeDecode s p = 3 * s := by
  rcases p with ⟨x, y⟩
  change x ≤ s + 2 at hx
  change y ≤ 7 at hy
  have casesX : x ≤ 2 ∨ 2 ≤ x ∧ x ≤ s ∨ s ≤ x := by omega
  rcases casesX with left | ⟨lo, hi⟩ | right <;>
    interval_cases y <;>
    simp (disch := omega) [snakeDecode, snakeReflection] <;> omega

/-- Extend an axis by repeating the same number of values on each boundary. -/
def symmetricPad (last margin point : Nat) : Nat := min last (point - margin)

theorem symmetricPad_reflect (last margin point : Nat) :
    symmetricPad last margin (last + 2 * margin - point) + symmetricPad last margin point = last := by
  unfold symmetricPad
  omega

theorem symmetricPad_near (last margin p q : Nat) (close : p ≤ q + 1) :
    symmetricPad last margin p ≤ symmetricPad last margin q + 1 := by
  unfold symmetricPad
  omega

theorem foldLabels_antipodal {Other Axis : Type} (s : Nat) (side : 3 ≤ s)
    (reflect : Other → Other) (boundary : Other → Prop)
    (old : Nat × Other → Axis → Bool)
    (antipodal : ∀ (oldX : Nat) (rest : Other) (axis : Axis), oldX ≤ 3 * s →
      (oldX = 0 ∨ oldX = 3 * s ∨ boundary rest) →
      old (3 * s - oldX, reflect rest) axis = !(old (oldX, rest) axis))
    (p : GridPoint) (rest : Other) (hx : p.x ≤ s + 2) (hy : p.y ≤ 7)
    (onBoundary : p.x = 0 ∨ p.x = s + 2 ∨ p.y = 0 ∨ p.y = 7 ∨ boundary rest)
    (axis : Option Axis) :
    foldLabels s old (fun sample _ => snakeDirection s sample.1) (snakeReflection s p, reflect rest) axis =
      !(foldLabels s old (fun sample _ => snakeDirection s sample.1) (p, rest) axis) := by
  have direction := snakeDirection_reflect s p side hx hy
  cases axis with
  | none => exact direction
  | some axis =>
    have cap := snakeCap_reflect s p hx hy
    cases capped : snakeCap s p with
    | true => simp only [foldLabels, cap, capped, ↓reduceIte]; exact direction
    | false =>
      have sum := snakeDecode_reflect s p side hx hy
      have oldX : snakeDecode s (snakeReflection s p) = 3 * s - snakeDecode s p := by omega
      have bound : snakeDecode s p ≤ 3 * s := by omega
      have oldBoundary : snakeDecode s p = 0 ∨ snakeDecode s p = 3 * s ∨ boundary rest := by
        rcases onBoundary with left | right | bottom | top | other
        · rcases p with ⟨x,y⟩
          change x = 0 at left
          subst x
          exact Or.inl (snakeBoundary_left s y capped)
        · right; left
          rcases p with ⟨x,y⟩
          change x = s + 2 at right
          subst x
          exact snakeBoundary_right s y side capped
        · simp [snakeCap, bottom] at capped
        · simp [snakeCap, top] at capped
        · exact Or.inr (Or.inr other)
      simp only [foldLabels, cap, capped, Bool.false_eq_true, ↓reduceIte, oldX]
      exact antipodal _ rest axis bound oldBoundary

end TFNP.PlanarPath
