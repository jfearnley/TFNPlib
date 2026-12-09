module

public import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnRestrictColor

/-!
# Compatible colorings at every dimension

A single grid coloring supplies all boundary levels by successive
restrictions. An edge stepping up one level then sees the same colors
on the shared grid vertices.
-/

namespace TFNP.Kuhn

@[expose] public section

def lowerColors : (height : Nat) → PointColor height → (n : Nat) → n ≤ height → PointColor n
  | 0, color, n, bound => (Nat.eq_zero_of_le_zero bound).symm ▸ color
  | height+1, color, n, bound =>
    if same : n = height+1 then same.symm ▸ color
    else lowerColors height (restrictColor color) n (by omega)

@[simp] theorem lowerColors_top (height : Nat) (color : PointColor height) :
    lowerColors height color height (le_refl _) = color := by
  cases height <;> simp only [lowerColors, ↓reduceDIte]

theorem lowerColors_under (height : Nat) (color : PointColor (height+1)) (n : Nat)
    (bound : n ≤ height) :
    lowerColors (height+1) color n (by omega) = lowerColors height (restrictColor color) n bound := by
  rw [lowerColors, dite_eq_right (by omega)]

structure ColorFamily (height : Nat) (side : Int) where
  color : (n : Nat) → n ≤ height → PointColor n
  proper : ∀ n (bound : n ≤ height), IsSperner side (color n bound)
  compatible : ∀ n (bound : n+1 ≤ height) (point : Fin n → Int),
    InOrderedSimplex side point →
    color (n+1) bound (prependZero point) = (color n (by omega) point).castSucc

theorem lowerColors_properties (height : Nat) (side : Int) (sideNonnegative : 0 ≤ side)
    (color : PointColor height) (proper : IsSperner side color) :
    (∀ n (bound : n ≤ height), IsSperner side (lowerColors height color n bound)) ∧
    (∀ n (bound : n+1 ≤ height) (point : Fin n → Int), InOrderedSimplex side point →
      lowerColors height color (n+1) bound (prependZero point) =
        (lowerColors height color n (by omega) point).castSucc) := by
  induction height with
  | zero =>
    constructor
    · intro n bound
      obtain rfl : n = 0 := Nat.eq_zero_of_le_zero bound
      simpa only [lowerColors_top] using proper
    · intro n bound
      omega
  | succ height ih =>
    have low := ih (restrictColor color) (proper.restrictColor sideNonnegative)
    constructor
    · intro n bound
      by_cases high : n = height+1
      · subst n
        simpa only [lowerColors_top] using proper
      · have lower : n ≤ height := by omega
        rw [lowerColors_under height color n lower]
        exact low.1 n lower
    · intro n bound point inDomain
      by_cases adjacent : n = height
      · subst n
        rw [lowerColors_top, lowerColors_under height color height (le_refl _), lowerColors_top]
        exact proper.restrictColor_compatible sideNonnegative inDomain
      · have lower : n+1 ≤ height := by omega
        rw [lowerColors_under height color (n+1) lower,
          lowerColors_under height color n (by omega)]
        exact low.2 n lower point inDomain

def ColorFamily.fromColor (height : Nat) (side : Int) (sideNonnegative : 0 ≤ side)
    (color : PointColor height) (proper : IsSperner side color) : ColorFamily height side :=
  let facts := lowerColors_properties height side sideNonnegative color proper
  ⟨lowerColors height color, facts.1, facts.2⟩

theorem ColorFamily.fromColor_top (height : Nat) (side : Int) (sideNonnegative : 0 ≤ side)
    (color : PointColor height) (proper : IsSperner side color) :
    (ColorFamily.fromColor height side sideNonnegative color proper).color height (le_refl _) = color := by
  exact lowerColors_top _ _

theorem ColorFamily.compatible_lift {height : Nat} {side : Int} (family : ColorFamily height side)
    {n : Nat} (bound : n+1 ≤ height) (s : Simplex n) (domain : s.InChamber side) (j : Fin (n+1)) :
    s.lift.labels (family.color (n+1) bound) j.castSucc =
      (s.labels (family.color n (by omega)) j).castSucc := by
  change family.color (n+1) bound (s.lift.vertex j.castSucc) = _
  rw [s.lift_vertex_prependZero]
  exact family.compatible n bound _ ((s.inChamber_iff side).mp domain j)

end

end TFNP.Kuhn
