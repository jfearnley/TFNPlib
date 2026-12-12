import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Pairing
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

/-! # Turn the action-pair gadgets into finite probability sums -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar Polymatrix
open scoped BigOperators

abbrev Register := Fin 10

def move : Register × Fin 2 ≃ Action := finProdFinEquiv

def negativeMove (r : Register) : Action := move (r, 0)

def positiveMove (r : Register) : Action := move (r, 1)

theorem register_move (a : Register × Fin 2) : register (move a).val = a.1.val :=
  congrArg (fun b : Register × Fin 2 => b.1.val) (move.symm_apply_apply a)

theorem signal_move (a : Register × Fin 2) : signal (move a).val = (a.2.val == 1) := by
  have eq := congrArg (fun b : Register × Fin 2 => b.2.val) (move.symm_apply_apply a)
  change (move a).val % 2 = a.2.val at eq
  simp only [signal, eq]

def mass (prob : Action → Rat) (r : Register) : Rat :=
  prob (negativeMove r) + prob (positiveMove r)

theorem mass_sum (prob : Action → Rat) :
    (∑ r, mass prob r) = ∑ a, prob a := by
  rw [← move.sum_comp, Fintype.sum_prod_type]
  simp [mass, negativeMove, positiveMove, Fin.sum_univ_two]

theorem action_exists_of_mass_pos (prob : Action → Rat) (r : Register) (h : 0 < mass prob r) :
    ∃ side : Fin 2, 0 < prob (move (r, side)) := by
  by_cases positive : 0 < prob (negativeMove r)
  · exact ⟨0, positive⟩
  · refine ⟨1, ?_⟩
    change 0 < prob (positiveMove r)
    unfold mass at h
    linarith [le_of_not_gt positive]

theorem filter_register (p : Action → Rat) (r : Register) (payoff : Rat) :
    (∑ a, p a * (if register a.val = r.val then payoff else 0)) = payoff * mass p r := by
  rw [← move.sum_comp, Fintype.sum_prod_type]
  simp only [register_move]
  have term (i : Register) :
      (∑ b : Fin 2, p (move (i, b)) * (if i.val = r.val then payoff else 0)) =
        if i = r then payoff * mass p r else 0 := by
    by_cases eq : i = r
    · subst i
      simp only [Fin.sum_univ_two, ↓reduceIte, mass, positiveMove, negativeMove]
      ring
    · have different : i.val ≠ r.val := fun same => eq (Fin.ext same)
      simp [different, eq]
  simp_rw [term]
  simp

theorem expected_bounded (m : PayoffMatrix) (a : Action) (p : Action → Rat) (B : Rat)
    (nonneg : ∀ i, 0 ≤ p i) (total : ∑ i, p i = 1)
    (entries : ∀ i : Action, -B ≤ (m.entry a i).toRat ∧ (m.entry a i).toRat ≤ B) :
    -B ≤ expected m a p ∧ expected m a p ≤ B := by
  have scaled (v : Rat) : (∑ i, p i * v) = v := by
    rw [← Finset.sum_mul, total, one_mul]
  constructor
  · rw [← scaled (-B)]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (entries i).1 (nonneg i))
  · rw [← scaled B]
    exact Finset.sum_le_sum (fun i _ => mul_le_mul_of_nonneg_left (entries i).2 (nonneg i))

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
