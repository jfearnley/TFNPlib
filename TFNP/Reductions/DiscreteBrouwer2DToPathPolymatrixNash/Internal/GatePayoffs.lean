import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.MixerEquilibrium

/-! # Calculate the ordinary payoff differences in a gate interaction -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open RegisterProgram Polymatrix
open scoped BigOperators

abbrev Move := Caterpillar.Action

def valueAt (p : Move → Rat) (i : Nat) : Rat :=
  if inside : i < 10 then p (positiveMove ⟨i, inside⟩) else 0

theorem indicator_toRat (test : Bool) : (indicator test).toRat = if test then 1 else 0 := by
  cases test <;> rfl

theorem atom_positive (a i : Nat) : 0 < (atom a i).denominator := by
  unfold atom indicator
  split <;> decide

theorem atom_expected (p : Move → Rat) (i : Nat) :
    (∑ a, p a * (atom a.val i).toRat) = valueAt p i := by
  rw [← move.sum_comp, Fintype.sum_prod_type]
  simp only [atom, indicator_toRat, register_move, signal_move]
  have inner (r : Register) :
      (∑ b : Fin 2, p (move (r, b)) * (if (b.val == 1) && (r.val == i) then 1 else 0)) =
        if r.val = i then p (positiveMove r) else 0 := by
    rw [Fin.sum_univ_two]
    by_cases hi : r.val = i
    · simp [hi, positiveMove]
    · simp [hi]
  simp only [inner, valueAt]
  split
  · rename_i valid
    let r : Register := ⟨i, valid⟩
    have eq (k : Register) : (k.val = i) = (k = r) := propext ⟨fun h => Fin.ext h, congrArg Fin.val⟩
    simp [eq, r]
  · rename_i invalid
    have eq (k : Register) : k.val ≠ i := fun h => invalid (h ▸ k.isLt)
    simp [eq]

def linearValue (p : Move → Rat) : Gate → Rat
  | .constant v => v.toRat * (1 / 10)
  | .copy i => valueAt p i
  | .add i j => valueAt p i + valueAt p j
  | .sub i j => valueAt p i - valueAt p j
  | .scale c i => c.toRat * valueAt p i

theorem coefficient_expected (p : Move → Rat) (total : ∑ i, p i = 1) (gate : Gate) :
    (∑ a, p a * (gateCoefficient gate a.val).toRat) = linearValue p gate := by
  cases gate with
  | constant v =>
    simp only [gateCoefficient, Rational.mulRaw_toRat, linearValue]
    rw [← Finset.sum_mul, total, one_mul]
    congr 1
    norm_num [Rational.toRat_eq_div]
  | copy i => exact atom_expected p i
  | add i j =>
    simp only [gateCoefficient, Rational.addRaw_toRat (atom_positive _ _) (atom_positive _ _),
      linearValue, mul_add, Finset.sum_add_distrib, atom_expected]
  | sub i j =>
    simp only [gateCoefficient, Rational.subRaw_toRat (atom_positive _ _) (atom_positive _ _),
      linearValue, mul_sub, Finset.sum_sub_distrib, atom_expected]
  | scale c i =>
    simp only [gateCoefficient, Rational.mulRaw_toRat, linearValue]
    simp_rw [mul_left_comm (p _) c.toRat]
    rw [← Finset.mul_sum, atom_expected]

/-- Changing one action inside the constraint pair compares the target
variable's probability with the affine input of the gate. -/
theorem constraint_scores (rule : GateRule) (r : Register)
    (source target : Move → Rat) (sourceTotal : ∑ a, source a = 1) (bit : Fin 2) :
    (∑ a : Move, source a * (constraintPayoff rule (!rule.forward) (move (r, bit)) a).toRat) +
      (∑ a : Move, target a * (constraintPayoff rule rule.forward (move (r, bit)) a).toRat) =
        if bit.val = 1 then valueAt target rule.target else linearValue source rule.operation := by
  have opposing : rule.forward ≠ !rule.forward := by cases rule.forward <;> decide
  have targetEq (a : Move) :
      (constraintPayoff rule rule.forward (move (r, bit)) a).toRat =
        if bit.val = 1 then (atom a.val rule.target).toRat else 0 := by
    unfold constraintPayoff
    simp only [beq_self_eq_true, ↓reduceIte, signal_move]
    split <;> simp [*, atom, indicator_toRat]
  simp only [targetEq]
  simp only [constraintPayoff, beq_iff_eq, opposing, ↓reduceIte, signal_move]
  by_cases hi : bit.val = 1
  · simp only [hi, ↓reduceIte, Rational.toRat_zero, mul_zero, Finset.sum_const_zero, zero_add, atom_expected]
  · simp only [hi, ↓reduceIte, mul_zero, Finset.sum_const_zero, add_zero, coefficient_expected _ sourceTotal]

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
