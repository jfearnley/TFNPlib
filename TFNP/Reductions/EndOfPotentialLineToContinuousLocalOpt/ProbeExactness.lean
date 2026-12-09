import TFNP.Data.Circuit.BooleanArithmetic
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddresses

/-! # A safe probe supplies exact digits and the correct interpolation stencil -/

namespace TFNP.MeteredSubdivision

theorem safeProbe_coordinates (width : Nat) (px py : ℚ) (probe : Fin 5)
    (x0 : 0 ≤ px) (y0 : 0 ≤ py)
    (fitX : (⌊px⌋ : ℤ).toNat+1 < 2^width) (fitY : (⌊py⌋ : ℤ).toNat+1 < 2^width)
    (safeX : probeSafe (px-(⌊px⌋ : ℚ)) probe) (safeY : probeSafe (py-(⌊py⌋ : ℚ)) probe) :
    ∃ a b : Nat, a < 2^width ∧ b < 2^width ∧
      softAddress probeMargin width (px+probeOffset probe) = (gridAddress width a).map BooleanArithmetic.bit ∧
      softAddress probeMargin width (py+probeOffset probe) = (gridAddress width b).map BooleanArithmetic.bit ∧
      ∀ samples : ℤ → ℤ → ℚ, gridStencil₂ samples a b px py = cartesianGrid samples px py := by
  let i := ⌊px⌋
  let j := ⌊py⌋
  let dx := px-(i : ℚ)
  let dy := py-(j : ℚ)
  let cx := probeCarry dx probe
  let cy := probeCarry dy probe
  have i0 : 0 ≤ i := Int.le_floor.mpr x0
  have j0 : 0 ≤ j := Int.le_floor.mpr y0
  have dx0 : 0 ≤ dx := sub_nonneg.mpr (Int.floor_le px)
  have dy0 : 0 ≤ dy := sub_nonneg.mpr (Int.floor_le py)
  have dx1 : dx ≤ 1 := by have h := Int.lt_floor_add_one px; dsimp only [dx,i]; linarith
  have dy1 : dy ≤ 1 := by have h := Int.lt_floor_add_one py; dsimp only [dy,j]; linarith
  have sx : cx ≤ 1 := by unfold cx probeCarry; split <;> omega
  have sy : cy ≤ 1 := by unfold cy probeCarry; split <;> omega
  have pxEq : (i : ℚ)+dx = px := by dsimp only [dx]; ring
  have pyEq : (j : ℚ)+dy = py := by dsimp only [dy]; ring
  have natX : (i.toNat : ℚ) = (i : ℚ) := by exact_mod_cast Int.toNat_of_nonneg i0
  have natY : (j.toNat : ℚ) = (j : ℚ) := by exact_mod_cast Int.toNat_of_nonneg j0
  have xDigits := probeAddress_exact width i.toNat dx probe dx0 fitX safeX
  have yDigits := probeAddress_exact width j.toNat dy probe dy0 fitY safeY
  rw [natX,pxEq] at xDigits
  rw [natY,pyEq] at yDigits
  exact ⟨i.toNat+cx,j.toNat+cy,by omega,by omega,xDigits,yDigits,fun samples => by
    rw [Nat.cast_add,Nat.cast_add,Int.toNat_of_nonneg i0,Int.toNat_of_nonneg j0,← pxEq,← pyEq,
      gridStencil₂_exact samples i j dx dy cx cy dx0 dx1 dy0 dy1 sx sy,
      cartesianGrid_on samples i j dx dy dx0 dx1 dy0 dy1]
    rfl⟩

end TFNP.MeteredSubdivision
