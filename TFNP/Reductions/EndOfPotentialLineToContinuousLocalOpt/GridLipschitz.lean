module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridInterpolation
public import Mathlib.Data.Rat.Floor

/-! # Lipschitz bounds for Cartesian interpolation of bounded grid samples -/

namespace TFNP.MeteredSubdivision

@[expose] public section

def blend (left right fraction : ℚ) : ℚ := (1-fraction)*left + fraction*right

def linearGrid (samples : ℤ → ℚ) (x : ℚ) : ℚ :=
  let cell := ⌊x⌋
  blend (samples cell) (samples (cell+1)) (x-cell)

theorem linearGrid_on (samples : ℤ → ℚ) (cell : ℤ) (x : ℚ) (lo : (cell : ℚ) ≤ x) (hi : x ≤ (cell : ℚ)+1) :
    linearGrid samples x = blend (samples cell) (samples (cell+1)) (x-cell) := by
  rcases lt_or_eq_of_le hi with inside | seam
  · have floor : ⌊x⌋ = cell := Int.floor_eq_iff.mpr ⟨lo,inside⟩
    simp only [linearGrid,floor]
  · have coord : x = ((cell+1 : ℤ) : ℚ) := by simpa only [Int.cast_add,Int.cast_one] using seam
    rw [coord]
    have integral : linearGrid samples ((cell+1 : ℤ) : ℚ) = samples (cell+1) := by
      simp [linearGrid,blend,Int.floor_intCast]
    rw [integral,show ((cell+1 : ℤ) : ℚ)-cell = 1 by push_cast; ring]
    simp [blend]

private theorem blend_bounded (left right t bound : ℚ) (a : |left| ≤ bound) (b : |right| ≤ bound)
    (lo : 0 ≤ t) (hi : t ≤ 1) : |blend left right t| ≤ bound := by
  have scale : 0 ≤ 1-t := sub_nonneg.mpr hi
  calc
    |blend left right t| ≤ |(1-t)*left| + |t*right| := abs_add_le ..
    _ ≤ (1-t)*bound+t*bound := by
      rw [abs_mul,abs_mul,abs_of_nonneg scale,abs_of_nonneg lo]
      exact add_le_add (mul_le_mul_of_nonneg_left a scale) (mul_le_mul_of_nonneg_left b lo)
    _ = bound := by ring

theorem linearGrid_bounded (samples : ℤ → ℚ) (bound : ℚ) (bounded : ∀ i, |samples i| ≤ bound) (x : ℚ) :
    |linearGrid samples x| ≤ bound := by
  unfold linearGrid
  exact blend_bounded _ _ _ _ (bounded _) (bounded _) (sub_nonneg.mpr (Int.floor_le x))
    (by have := Int.lt_floor_add_one x; linarith)

private theorem linearGrid_oneCell (samples : ℤ → ℚ) (bound : ℚ) (bounded : ∀ i, |samples i| ≤ bound)
    (cell : ℤ) (x y : ℚ) (lo : (cell : ℚ) ≤ x) (ordered : x ≤ y) (hi : y ≤ (cell : ℚ)+1) :
    |linearGrid samples y - linearGrid samples x| ≤ (2*bound)*(y-x) := by
  rw [linearGrid_on samples cell x lo (ordered.trans hi),linearGrid_on samples cell y (lo.trans ordered) hi]
  have delta : blend (samples cell) (samples (cell+1)) (y-cell) - blend (samples cell) (samples (cell+1)) (x-cell) =
      (samples (cell+1)-samples cell)*(y-x) := by unfold blend; ring
  rw [delta,abs_mul,abs_of_nonneg (sub_nonneg.mpr ordered)]
  apply mul_le_mul_of_nonneg_right _ (sub_nonneg.mpr ordered)
  exact (abs_sub_le (samples (cell+1)) 0 (samples cell)).trans (by
    rw [sub_zero,zero_sub,abs_neg,two_mul]
    exact add_le_add (bounded _) (bounded _))

private theorem linearGrid_ordered (samples : ℤ → ℚ) (bound : ℚ) (bounded : ∀ i, |samples i| ≤ bound)
    (x y : ℚ) (order : x ≤ y) : |linearGrid samples y - linearGrid samples x| ≤ (2*bound)*(y-x) := by
  by_cases remote : 1 ≤ y-x
  · have size := add_le_add (linearGrid_bounded samples bound bounded y) (linearGrid_bounded samples bound bounded x)
    have abs := abs_sub_le (linearGrid samples y) 0 (linearGrid samples x)
    rw [sub_zero,zero_sub,abs_neg] at abs
    have nonneg := (abs_nonneg (samples 0)).trans (bounded 0)
    have scale := mul_le_mul_of_nonneg_left remote (mul_nonneg (by norm_num : (0:ℚ) ≤ 2) nonneg)
    linarith only [abs,size,scale]
  · let k := ⌊x⌋
    let seam : ℚ := (k : ℚ)+1
    have low : (k : ℚ) ≤ x := Int.floor_le x
    have less : x < seam := Int.lt_floor_add_one x
    by_cases first : y ≤ seam
    · exact linearGrid_oneCell samples bound bounded k x y low order first
    · have later : seam ≤ y := le_of_not_ge first
      have after : y ≤ ((k+1 : ℤ) : ℚ)+1 := by
        push_cast
        dsimp only [seam] at less
        linarith
      have a := linearGrid_oneCell samples bound bounded k x seam low less.le (le_refl _)
      have b := linearGrid_oneCell samples bound bounded (k+1) seam y (by simp [seam]) later after
      exact (abs_sub_le (linearGrid samples y) (linearGrid samples seam) (linearGrid samples x)).trans
        ((add_le_add b a).trans_eq (by ring))

theorem linearGrid_lipschitz (samples : ℤ → ℚ) (bound : ℚ) (bounded : ∀ i, |samples i| ≤ bound) (x y : ℚ) :
    |linearGrid samples x - linearGrid samples y| ≤ (2*bound)*|x-y| := by
  rcases le_total x y with xy | yx
  · rw [abs_sub_comm (linearGrid samples x) (linearGrid samples y),abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr xy)]
    exact linearGrid_ordered samples bound bounded x y xy
  · rw [abs_of_nonneg (sub_nonneg.mpr yx)]
    exact linearGrid_ordered samples bound bounded y x yx

def cartesianGrid (samples : ℤ → ℤ → ℚ) (x y : ℚ) : ℚ :=
  linearGrid (fun i => linearGrid (samples i) y) x

theorem cartesianGrid_on (samples : ℤ → ℤ → ℚ) (i j : ℤ) (x y : ℚ)
    (xlo : 0 ≤ x) (xhi : x ≤ 1) (ylo : 0 ≤ y) (yhi : y ≤ 1) :
    cartesianGrid samples ((i : ℚ)+x) ((j : ℚ)+y) =
      blend (blend (samples i j) (samples i (j+1)) y) (blend (samples (i+1) j) (samples (i+1) (j+1)) y) x := by
  unfold cartesianGrid
  rw [linearGrid_on _ i _ (by linarith) (by linarith),linearGrid_on _ j _ (by linarith) (by linarith),
    linearGrid_on _ j _ (by linarith) (by linarith)]
  simp only [add_sub_cancel_left]

theorem cartesianGrid_bounded (samples : ℤ → ℤ → ℚ) (bound : ℚ) (bounded : ∀ i j, |samples i j| ≤ bound)
    (x y : ℚ) : |cartesianGrid samples x y| ≤ bound :=
  linearGrid_bounded _ bound (fun i => linearGrid_bounded _ bound (bounded i) y) x

theorem cartesianGrid_lipschitz (samples : ℤ → ℤ → ℚ) (bound : ℚ) (bounded : ∀ i j, |samples i j| ≤ bound)
    (a b x y : ℚ) :
    |cartesianGrid samples a b - cartesianGrid samples x y| ≤ (2*bound)*(|a-x|+|b-y|) := by
  have horizontal := linearGrid_lipschitz (fun i => linearGrid (samples i) b) bound
    (fun i => linearGrid_bounded (samples i) bound (bounded i) b) a x
  have vertical : |cartesianGrid samples x b-cartesianGrid samples x y| ≤ (2*bound)*|b-y| := by
    let k := ⌊x⌋
    let t := x-(k : ℚ)
    have lo : 0 ≤ t := sub_nonneg.mpr (Int.floor_le x)
    have hi : t ≤ 1 := by have h := Int.lt_floor_add_one x; change x-(⌊x⌋ : ℚ) ≤ 1; linarith
    have values : cartesianGrid samples x b-cartesianGrid samples x y =
        blend (linearGrid (samples k) b-linearGrid (samples k) y)
          (linearGrid (samples (k+1)) b-linearGrid (samples (k+1)) y) t := by
      unfold cartesianGrid linearGrid blend
      dsimp only [k,t]
      ring
    rw [values]
    exact blend_bounded _ _ _ _ (linearGrid_lipschitz _ _ (bounded k) b y)
      (linearGrid_lipschitz _ _ (bounded (k+1)) b y) lo hi
  exact (abs_sub_le (cartesianGrid samples a b) (cartesianGrid samples x b) (cartesianGrid samples x y)).trans
    ((add_le_add horizontal vertical).trans_eq (by ring))

end

end TFNP.MeteredSubdivision
