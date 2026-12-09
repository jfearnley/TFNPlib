module

public import Mathlib.Data.Rat.Lemmas
public import Mathlib.Tactic.NormNum

/-! # Arithmetic gate formulas on Boolean values -/

namespace TFNP.BooleanArithmetic

@[expose] public section

def bit (value : Bool) : ℚ := if value then 1 else 0

def complement (value : ℚ) : ℚ := 1-value

def agreement (a b : ℚ) : ℚ := 1-(max a b-min a b)

def select (condition yes no : ℚ) : ℚ :=
  max (min condition yes) (min (complement condition) no)

@[simp] theorem complement_bit (a : Bool) : complement (bit a) = bit (!a) := by
  cases a <;> norm_num [complement,bit]

@[simp] theorem min_bit (a b : Bool) : min (bit a) (bit b) = bit (a && b) := by
  cases a <;> cases b <;> norm_num [bit]

@[simp] theorem max_bit (a b : Bool) : max (bit a) (bit b) = bit (a || b) := by
  cases a <;> cases b <;> norm_num [bit]

@[simp] theorem agreement_bit (a b : Bool) : agreement (bit a) (bit b) = bit (a == b) := by
  cases a <;> cases b <;> norm_num [agreement,bit]

@[simp] theorem select_bit (c a b : Bool) : select (bit c) (bit a) (bit b) = bit (if c then a else b) := by
  cases c <;> cases a <;> cases b <;> norm_num [select,complement,bit]

theorem agreement_unit (a b : ℚ) (alo : 0 ≤ a) (ahi : a ≤ 1) (blo : 0 ≤ b) (bhi : b ≤ 1) :
    0 ≤ agreement a b ∧ agreement a b ≤ 1 := by
  have low : 0 ≤ min a b := le_min alo blo
  have high : max a b ≤ 1 := max_le ahi bhi
  have middle : min a b ≤ max a b := (min_le_left ..).trans (le_max_left ..)
  unfold agreement
  exact ⟨sub_nonneg.mpr (sub_le_self _ low |>.trans high),sub_le_self _ (sub_nonneg.mpr middle)⟩

theorem select_unit (c a b : ℚ) (aUnit : 0 ≤ a ∧ a ≤ 1) (bUnit : 0 ≤ b ∧ b ≤ 1) :
    0 ≤ select c a b ∧ select c a b ≤ 1 := by
  refine ⟨?_,max_le ((min_le_right ..).trans aUnit.2) ((min_le_right ..).trans bUnit.2)⟩
  by_cases positive : 0 ≤ c
  · exact (le_min positive aUnit.1).trans (le_max_left ..)
  · exact (le_min (sub_nonneg.mpr ((le_of_not_ge positive).trans zero_le_one)) bUnit.1).trans (le_max_right ..)

end

end TFNP.BooleanArithmetic
