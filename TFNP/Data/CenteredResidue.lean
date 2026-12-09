module

public import Mathlib.Data.ZMod.ValMinAbs
public import Mathlib.Tactic

/-! # The centered integer representative of a residue class -/

namespace TFNP.LinearSystem

@[expose] public section

def symmetricResidue (modulus : Nat) (value : Int) : Int :=
  let m := Int.ofNat (modulus + 1)
  let residue := value % m
  if 2 * residue ≤ m then residue else residue - m

private theorem symmetricResidue_cast (modulus : Nat) (value : Int) :
    (symmetricResidue modulus value : ZMod (modulus + 1)) = value := by
  let m : Int := Int.ofNat (modulus + 1)
  let residue := value % m
  change ((if 2 * residue ≤ m then residue else residue - m : Int) : ZMod (modulus + 1)) = value
  have cast : (residue : ZMod (modulus + 1)) = value := ZMod.intCast_mod value (modulus + 1)
  have zero : (m : ZMod (modulus + 1)) = 0 := by
    rw [show m = ((modulus + 1 : Nat) : Int) from rfl, Int.cast_natCast, ZMod.natCast_self]
  split
  · exact cast
  · rw [Int.cast_sub, cast, zero, sub_zero]

private theorem symmetricResidue_interval (modulus : Nat) (value : Int) :
    symmetricResidue modulus value * 2 ∈ Set.Ioc (-(modulus + 1 : Nat) : Int) (modulus + 1 : Nat) := by
  let m : Int := Int.ofNat (modulus + 1)
  have positive : 0 < m := by
    change (0 : Int) < ((modulus + 1 : Nat) : Int)
    exact_mod_cast Nat.succ_pos modulus
  have lower : 0 ≤ value % m := Int.emod_nonneg _ positive.ne'
  have upper : value % m < m := Int.emod_lt_of_pos _ positive
  change -m < symmetricResidue modulus value * 2 ∧ symmetricResidue modulus value * 2 ≤ m
  change -m < (if 2 * (value % m) ≤ m then value % m else value % m - m) * 2 ∧
    (if 2 * (value % m) ≤ m then value % m else value % m - m) * 2 ≤ m
  split <;> omega

/-- Recover a signed integer from any congruent representative when its
magnitude lies strictly inside the centered interval. -/
theorem symmetricResidue_eq_of_cast (modulus : Nat) (residue target : Int)
    (same : (residue : ZMod (modulus + 1)) = target) (small : 2 * target.natAbs < modulus + 1) :
    symmetricResidue modulus residue = target := by
  let x := (residue : ZMod (modulus + 1))
  have original : target * 2 ∈ Set.Ioc (-(modulus + 1 : Nat) : Int) (modulus + 1 : Nat) := by
    have absBound : (2 : Int) * |target| < (modulus + 1 : Nat) := by
      rw [Int.abs_eq_natAbs]
      exact_mod_cast small
    have up := le_abs_self target
    have lo := neg_le_abs target
    change -(modulus + 1 : Nat) < target * 2 ∧ target * 2 ≤ (modulus + 1 : Nat)
    omega
  have result := (ZMod.valMinAbs_spec x (symmetricResidue modulus residue)).mpr
    ⟨(symmetricResidue_cast modulus residue).symm, symmetricResidue_interval modulus residue⟩
  exact result.symm.trans ((ZMod.valMinAbs_spec x target).mpr ⟨same, original⟩)

end

end TFNP.LinearSystem
