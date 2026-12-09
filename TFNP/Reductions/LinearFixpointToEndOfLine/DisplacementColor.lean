module

public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Coloring a simplex by displacement

A positive surplus in one coordinate supplies that coordinate's color.
If no coordinate has positive surplus, the unused mass of the simplex
supplies the remaining color.
-/

namespace TFNP.Kuhn

open scoped BigOperators

@[expose] public section

def displacementIndex {n : Nat} (point image : Fin n → Rat) : Option (Fin n) :=
  (List.finRange n).find? (fun i => image i < point i)

/-- Color zero represents unused mass. The coordinate colors are reversed
so that the highest color belongs to coordinate zero. -/
def displacementColor {n : Nat} (point image : Fin n → Rat) : Fin (n+1) :=
  match displacementIndex point image with
  | none => 0
  | some i => i.rev.succ

theorem displacementIndex_none {n : Nat} (point image : Fin n → Rat) :
    displacementIndex point image = none ↔ ∀ i, point i ≤ image i := by
  simp only [displacementIndex, List.find?_eq_none, List.mem_finRange, decide_eq_true_eq,
    true_implies, not_lt]

theorem displacementIndex_some {n : Nat} (point image : Fin n → Rat) (i : Fin n)
    (found : displacementIndex point image = some i) : image i < point i :=
  decide_eq_true_eq.mp (List.find?_eq_some_iff_append.mp found).1

theorem displacementColor_zero {n : Nat} (point image : Fin n → Rat) :
    displacementColor point image = 0 ↔ ∀ i, point i ≤ image i := by
  rw [← displacementIndex_none]
  cases chosen : displacementIndex point image with
  | none => simp [displacementColor, chosen]
  | some i => simp [displacementColor, chosen]

theorem displacementColor_coordinate {n : Nat} (point image : Fin n → Rat) (i : Fin n)
    (colored : displacementColor point image = i.rev.succ) : image i < point i := by
  unfold displacementColor at colored
  split at colored
  · exact False.elim (Fin.succ_ne_zero _ colored.symm)
  · rename_i j found
    have same : j = i := Fin.rev_injective (Fin.succ_injective n colored)
    exact displacementIndex_some _ _ _ (same ▸ found)

/-- A point with color zero lies away from the upper face of the simplex. -/
theorem displacementColor_zero_interior {n : Nat} (point image : Fin n → Rat) (side : Rat)
    (imageMass : ∑ i, image i < side) (colored : displacementColor point image = 0) :
    ∑ i, point i < side :=
  (Finset.sum_le_sum fun i _ => (displacementColor_zero point image).mp colored i).trans_lt imageMass

/-- A coordinate color can occur only where that coordinate is positive. -/
theorem displacementColor_coordinate_interior {n : Nat} (point image : Fin n → Rat) (i : Fin n)
    (imageNonnegative : 0 ≤ image i) (colored : displacementColor point image = i.rev.succ) :
    0 < point i :=
  imageNonnegative.trans_lt (displacementColor_coordinate point image i colored)

/-- A small contraction makes a cube-valued image have strictly less
mass than the ambient simplex of total mass equal to the dimension. -/
theorem contracted_mass {n : Nat} (dimension : 0 < n) (image : Fin n → Rat)
    (upper : ∀ i, image i ≤ 1) (scale : Rat) (scaleNonnegative : 0 ≤ scale) (scaleSmall : scale < 1) :
    ∑ i, scale * image i < (n : Rat) := by
  have positive : (0 : Rat) < n := by exact_mod_cast dimension
  calc
    _ ≤ ∑ _ : Fin n, scale := Finset.sum_le_sum fun i _ => by
      simpa only [mul_one] using mul_le_mul_of_nonneg_left (upper i) scaleNonnegative
    _ = (n : Rat) * scale := by simp
    _ < (n : Rat) * 1 := mul_lt_mul_of_pos_left scaleSmall positive
    _ = _ := mul_one _

end

end TFNP.Kuhn
