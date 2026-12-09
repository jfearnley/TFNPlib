module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridProbes

/-!
# Local interpolation at a shifted grid address

A three-point stencil covers the two integer neighbors of the original
coordinate whether or not the probe crossed a grid line. The two-dimensional
stencil uses the same formula independently along each axis.
-/

namespace TFNP.MeteredSubdivision

@[expose] public section

def gridHat (distance : ℚ) : ℚ := max 0 (1 - |distance|)

private theorem gridHat_outside (z : ℚ) (outside : 1 ≤ |z|) : gridHat z = 0 := by
  exact max_eq_left (sub_nonpos.mpr outside)

private theorem gridHat_positive (z : ℚ) (lo : 0 ≤ z) (hi : z ≤ 1) : gridHat z = 1-z := by
  simp [gridHat,abs_of_nonneg lo,max_eq_right (sub_nonneg.mpr hi)]

private theorem gridHat_negative (z : ℚ) (lo : -1 ≤ z) (hi : z ≤ 0) : gridHat z = 1+z := by
  rw [gridHat,abs_of_nonpos hi,sub_neg_eq_add,max_eq_right (by linarith)]

def gridStencil (height : ℤ → ℚ) (address : ℤ) (x : ℚ) : ℚ :=
  gridHat (x-((address-1 : ℤ) : ℚ))*height (address-1) +
    gridHat (x-(address : ℚ))*height address +
    gridHat (x-((address+1 : ℤ) : ℚ))*height (address+1)

theorem gridStencil_exact (height : ℤ → ℚ) (address : ℤ) (fraction : ℚ) (carry : Nat)
    (lo : 0 ≤ fraction) (hi : fraction ≤ 1) (moves : carry ≤ 1) :
    gridStencil height (address+carry) ((address : ℚ)+fraction) =
      (1-fraction)*height address + fraction*height (address+1) := by
  have cases : carry = 0 ∨ carry = 1 := by omega
  rcases cases with rfl | rfl
  · simp only [Nat.cast_zero,add_zero,gridStencil,Int.cast_sub,Int.cast_add,Int.cast_one]
    rw [show (address : ℚ)+fraction-((address : ℚ)-1) = fraction+1 by ring,
      show (address : ℚ)+fraction-(address : ℚ) = fraction by ring,
      show (address : ℚ)+fraction-((address : ℚ)+1) = fraction-1 by ring]
    rw [gridHat_outside _ (by rw [abs_of_nonneg (by linarith)]; linarith),gridHat_positive _ lo hi,
      gridHat_negative _ (by linarith) (by linarith),zero_mul,zero_add,show 1+(fraction-1) = fraction by ring]
  · simp only [Nat.cast_one,Int.add_sub_cancel,gridStencil,Int.cast_add,Int.cast_one]
    rw [show (address : ℚ)+fraction-(address : ℚ) = fraction by ring,
      show (address : ℚ)+fraction-((address : ℚ)+1) = fraction-1 by ring,
      show (address : ℚ)+fraction-((address : ℚ)+1+1) = fraction-2 by ring]
    rw [gridHat_outside (fraction-2) (by rw [abs_of_nonpos (by linarith)]; linarith),gridHat_positive _ lo hi,
      gridHat_negative _ (by linarith) (by linarith),zero_mul,add_zero,show 1+(fraction-1) = fraction by ring]

def gridStencil₂ (height : ℤ → ℤ → ℚ) (a b : ℤ) (x y : ℚ) : ℚ :=
  gridStencil (fun i => gridStencil (height i) b y) a x

theorem gridStencil₂_exact (height : ℤ → ℤ → ℚ) (a b : ℤ) (x y : ℚ) (da db : Nat)
    (xlo : 0 ≤ x) (xhi : x ≤ 1) (ylo : 0 ≤ y) (yhi : y ≤ 1) (xa : da ≤ 1) (yb : db ≤ 1) :
    gridStencil₂ height (a+da) (b+db) ((a : ℚ)+x) ((b : ℚ)+y) =
      (1-x)*((1-y)*height a b + y*height a (b+1)) +
        x*((1-y)*height (a+1) b + y*height (a+1) (b+1)) := by
  unfold gridStencil₂
  rw [gridStencil_exact _ a x da xlo xhi xa,gridStencil_exact _ b y db ylo yhi yb,
    gridStencil_exact _ b y db ylo yhi yb]

end

end TFNP.MeteredSubdivision
