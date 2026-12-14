import TFNP.Data.GraphicalGame.BinaryTables

/-! # Unanimous events at the well-supported purification gadget -/

namespace TFNP.GraphicalGame

open BernoulliCount

@[simp] theorem expect_all_zero (ps : List Rat) (pure : ∀ p ∈ ps, p = 0) (f : Nat → Rat) :
    expect ps f = f 0 := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    rw [expect, pure p List.mem_cons_self, sub_zero, one_mul, zero_mul, add_zero]
    exact ih (fun q h => pure q (List.mem_cons_of_mem p h))

@[simp] theorem expect_all_one (ps : List Rat) (pure : ∀ p ∈ ps, p = 1) (f : Nat → Rat) :
    expect ps f = f ps.length := by
  induction ps generalizing f with
  | nil => rfl
  | cons p ps ih =>
    rw [expect, pure p List.mem_cons_self, sub_self, zero_mul, one_mul, zero_add]
    exact ih (fun q h => pure q (List.mem_cons_of_mem p h)) (fun k => f (k + 1))

theorem expect_all_successes (ps : List Rat) :
    expect ps (fun n => indicator (n == ps.length)) = ps.prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have impossible : expect ps (fun n => indicator (n == (p :: ps).length)) = 0 := by
      rw [← expect_const ps 0]
      apply expect_congr
      intro n hn
      simp [indicator]
      omega
    have shift : expect ps (fun n => indicator (n + 1 == (p :: ps).length)) = ps.prod := by
      rw [← ih]
      apply expect_congr
      intro n _
      simp [indicator]
    rw [expect, impossible, shift, mul_zero, zero_add, List.prod_cons]

theorem expect_no_successes (ps : List Rat) :
    expect ps (fun n => indicator (n == 0)) = (ps.map (fun p => 1 - p)).prod := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    have impossible : expect ps (fun n => indicator (n + 1 == 0)) = 0 := by
      rw [← expect_const ps 0]
      apply expect_congr
      intro n _
      simp [indicator]
    rw [expect, ih, impossible, mul_zero, add_zero, List.map_cons, List.prod_cons]

theorem unanimous_product_bound (ps : List Rat) (unit : ∀ p ∈ ps, Polymatrix.InUnit p) :
    ps.prod * (ps.map (fun p => 1 - p)).prod ≤ (1 / 4 : Rat) ^ ps.length := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
    have hp := unit p List.mem_cons_self
    have bound := ih (fun q present => unit q (List.mem_cons_of_mem p present))
    have step : p * (1 - p) ≤ (1 / 4 : Rat) := by nlinarith [sq_nonneg (p - 1 / 2)]
    have factor := mul_nonneg hp.1 (sub_nonneg.mpr hp.2)
    calc
      _ = p * (1 - p) * (ps.prod * (ps.map (fun p => 1 - p)).prod) := by
        simp only [List.prod_cons, List.map_cons]
        ring
      _ ≤ p * (1 - p) * (1 / 4 : Rat) ^ ps.length := mul_le_mul_of_nonneg_left bound factor
      _ ≤ (1 / 4 : Rat) * (1 / 4 : Rat) ^ ps.length :=
        mul_le_mul_of_nonneg_right step (pow_nonneg (by norm_num) _)
      _ = _ := by rw [List.length_cons, pow_succ, mul_comm]

theorem unanimous_small (ps : List Rat) (unit : ∀ p ∈ ps, Polymatrix.InUnit p) :
    ps.prod ≤ (1 / 2 : Rat) ^ ps.length ∨
      (ps.map (fun p => 1 - p)).prod ≤ (1 / 2 : Rat) ^ ps.length := by
  let radius : Rat := (1 / 2 : Rat) ^ ps.length
  have positive : 0 < radius := pow_pos (by norm_num) _
  by_contra impossible
  push Not at impossible
  have product : radius * radius < ps.prod * (ps.map (fun p => 1 - p)).prod :=
    (mul_lt_mul_of_pos_right impossible.1 positive).trans
      (mul_lt_mul_of_pos_left impossible.2 (positive.trans impossible.1))
  have square : radius * radius = (1 / 4 : Rat) ^ ps.length := by
    dsimp only [radius]
    rw [← mul_pow]
    norm_num
  rw [square] at product
  exact (not_lt_of_ge (unanimous_product_bound ps unit)) product

end TFNP.GraphicalGame
