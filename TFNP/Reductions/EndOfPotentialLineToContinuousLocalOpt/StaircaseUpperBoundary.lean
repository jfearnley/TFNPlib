import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseInteriorRecovery
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSide

/-! # Steps near the upper and right boundaries improve in the background -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine

def staircaseClip (side : Nat) (r : ℚ) : ℚ := max 0 (min side r)

def staircaseAdvance (side : Nat) (path : ℤ × ℤ → Bool) (px py : ℚ) : ℚ × ℚ :=
  let field := staircaseVelocity path px py
  let δ := staircaseStepSize side
  (staircaseClip side (px+δ*field.1),staircaseClip side (py+δ*field.2))

private theorem outside_picture (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : ℤ)
    (far : (staircaseSide x : ℤ)-4 ≤ a ∨ (staircaseSide x : ℤ)-4 ≤ b) :
    staircasePicture x (a,b) = false := by
  have margin : (staircaseSide x : ℤ) = 32*(staircaseAddressLimit x : ℤ)+16 := by
    simp [staircaseSide]
  by_cases x0 : 0 ≤ a
  · exact staircasePicture_far x valid a b (by omega) x0
  · have yNotZero : b ≠ 0 := by omega
    simp [staircasePicture,not_le.mp x0,beq_eq_false_iff_ne.mpr yNotZero]

private theorem outside_color (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (a b : ℤ)
    (far : (staircaseSide x : ℤ)-2 ≤ a ∨ (staircaseSide x : ℤ)-2 ≤ b) :
    staircaseColor (staircasePicture x) (a,b) = .southwest := by
  have clear (i j : ℤ) (iNear : a-2 ≤ i) (jNear : b-2 ≤ j) : staircasePicture x (i,j) = false :=
    outside_picture x valid i j (by omega)
  simp (disch := omega) only [staircaseColor,touchesTop,touchesBottom,eastToNorthTurn,northToEastTurn,clear,
    Bool.false_and,Bool.false_or,Bool.false_eq_true,↓reduceIte]

theorem staircaseOutside_values (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (px py : ℚ)
    (far : (staircaseSide x : ℚ)-2 ≤ px ∨ (staircaseSide x : ℚ)-2 ≤ py) :
    staircaseVelocity (staircasePicture x) px py = (-1,-1) ∧
      staircaseHeight (staircaseSide x) (staircasePicture x) px py = 2*(staircaseSide x : ℚ)-px-py := by
  let side := staircaseSide x
  let cf := fun i j : ℤ => staircaseColor (staircasePicture x) (i,j)
  let i := ⌊px⌋
  let j := ⌊py⌋
  let a := px-(i : ℚ)
  let b := py-(j : ℚ)
  have along : (side : ℤ)-2 ≤ i ∨ (side : ℤ)-2 ≤ j := by
    rcases far with left | right
    · exact Or.inl (Int.le_floor.mpr (by push_cast; exact left))
    · exact Or.inr (Int.le_floor.mpr (by push_cast; exact right))
  have bg (m n : ℤ) (east : i ≤ m) (north : j ≤ n) : cf m n = .southwest :=
    outside_color x valid m n (by omega)
  have a0 : 0 ≤ a := sub_nonneg.mpr (Int.floor_le px)
  have b0 : 0 ≤ b := sub_nonneg.mpr (Int.floor_le py)
  have a1 : a ≤ 1 := by have h := Int.lt_floor_add_one px; dsimp only [a,i]; linarith
  have b1 : b ≤ 1 := by have h := Int.lt_floor_add_one py; dsimp only [b,j]; linarith
  have xEq : (i : ℚ)+a = px := by dsimp only [a]; ring
  have yEq : (j : ℚ)+b = py := by dsimp only [b]; ring
  have flat (samples : StaircaseColor → ℚ) :
      cartesianGrid (fun i j => samples (cf i j)) px py = samples .southwest := by
    rw [← xEq,← yEq,cartesianGrid_on _ i j a b a0 a1 b0 b1,
      bg i j le_rfl le_rfl,bg i (j+1) le_rfl (by omega),bg (i+1) j (by omega) le_rfl,
      bg (i+1) (j+1) (by omega) (by omega)]
    unfold blend
    ring
  constructor
  · exact Prod.ext (flat (fun c => c.displacement.1)) (flat (fun c => c.displacement.2))
  · change cartesianGrid (fun m n => (cf m n).height side (m,n)) px py = _
    rw [← xEq,← yEq,cartesianGrid_on _ i j a b a0 a1 b0 b1,
      bg i j le_rfl le_rfl,bg i (j+1) le_rfl (by omega),bg (i+1) j (by omega) le_rfl,
      bg (i+1) (j+1) (by omega) (by omega)]
    simp only [StaircaseColor.height,Int.cast_add,Int.cast_one]
    unfold blend
    ring

theorem staircaseUpperBoundary_gain (x : EndOfPotentialLine.Instance) (valid : x.valid = true) (px py : ℚ)
    (inside : 0 ≤ px ∧ px ≤ staircaseSide x ∧ 0 ≤ py ∧ py ≤ staircaseSide x)
    (nearUpper : (staircaseSide x : ℚ)-1 ≤ px ∨ (staircaseSide x : ℚ)-1 ≤ py) :
    let side := staircaseSide x
    let path := staircasePicture x
    let dest := staircaseAdvance side path px py
    staircaseStepSize side ≤ staircaseHeight side path dest.1 dest.2-staircaseHeight side path px py := by
  let side := staircaseSide x
  let δ := staircaseStepSize side
  have nearStart : (side : ℚ)-2 ≤ px ∨ (side : ℚ)-2 ≤ py := by
    exact nearUpper.imp (fun a => by linarith) (fun b => by linarith)
  obtain ⟨field,start⟩ := staircaseOutside_values x valid px py nearStart
  have δ0 := (staircaseStepSize_pos side).le
  have δ1 := staircaseStepSize_le_one side
  have sideLarge : (2 : ℚ) ≤ side := by
    unfold side staircaseSide
    push_cast
    linarith only [Nat.cast_nonneg (α := ℚ) (staircaseAddressLimit x)]
  have clamp (r : ℚ) (leSide : r ≤ side) : staircaseClip side (r+δ*(-1)) = max 0 (r-δ) := by
    unfold staircaseClip
    rw [min_eq_right (by nlinarith : r+δ*(-1) ≤ side)]
    ring_nf
  have closer (r : ℚ) (near : (side : ℚ)-1 ≤ r) : max 0 (r-δ) = r-δ := max_eq_right (by linarith)
  change δ ≤ staircaseHeight side (staircasePicture x)
    (staircaseAdvance side (staircasePicture x) px py).1 (staircaseAdvance side (staircasePicture x) px py).2 -
    staircaseHeight side (staircasePicture x) px py
  unfold staircaseAdvance
  rw [field]
  dsimp only
  rw [clamp px inside.2.1,clamp py inside.2.2.2,start]
  have nearEnd : (side : ℚ)-2 ≤ max 0 (px-δ) ∨ (side : ℚ)-2 ≤ max 0 (py-δ) := by
    exact nearUpper.imp (fun h => (by linarith : (side : ℚ)-2 ≤ px-δ).trans (le_max_right ..))
      (fun h => (by linarith : (side : ℚ)-2 ≤ py-δ).trans (le_max_right ..))
  rw [(staircaseOutside_values x valid _ _ nearEnd).2]
  rcases nearUpper with alongX | alongY
  · rw [closer px alongX]
    have moveY : max 0 (py-δ) ≤ py := max_le inside.2.2.1 (sub_le_self _ δ0)
    linarith
  · rw [closer py alongY]
    have moveX : max 0 (px-δ) ≤ px := max_le inside.1 (sub_le_self _ δ0)
    linarith

end TFNP.MeteredSubdivision
