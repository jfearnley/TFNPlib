import TFNP.Reductions.GraphicalGameToBrouwer.MapSemantics
import TFNP.Data.GraphicalGame.Evaluation

/-! # The advertised Lipschitz bound holds on the whole unit cube -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame ContinuousLocalOpt RationalCircuit

theorem sample_mixed {ε : Rational} {g : Game} {s : Brouwer.Sample}
    (checked : s.check (instanceMap (ε, g)) = true) : mixed g s.point = true := by
  obtain ⟨width, cube, _, _⟩ := s.checked checked
  refine Bool.and_eq_true_iff.mpr ⟨beq_iff_eq.mpr (width.trans (updateCircuit_inputs g)), ?_⟩
  apply List.all_eq_true.mpr
  intro q member
  have ok := (inUnit_iff q).mp (List.all_eq_true.mp cube q member)
  exact (Polymatrix.Rational.probability_iff q).mpr ok

theorem payoff_difference (g : Game) (valid : g.valid = true) (p q : Profile)
    (hp : mixed g p = true) (hq : mixed g q = true)
    {distance : Rat} (nonneg : 0 ≤ distance)
    (near : ∀ j < g.players.length, |(probabilityAt p j).toRat - (probabilityAt q j).toRat| ≤ distance)
    (i : Nat) (hi : i < g.players.length) (action : Bool) :
    |g.players[i].value (fun j => (probabilityAt p j).toRat) action -
      g.players[i].value (fun j => (probabilityAt q j).toRat) action| ≤ g.players.length * distance := by
  let player := g.players[i]
  obtain ⟨indices, distinct, table⟩ := (player.valid_iff g.players.length i).mp (g.valid_player_iff.mp valid i hi)
  have small : player.neighbors.length ≤ g.players.length := by
    have contained : player.neighbors.toFinset ⊆ Finset.range g.players.length := by
      intro j member
      exact Finset.mem_range.mpr (indices j (List.mem_toFinset.mp member)).1
    have cap := Finset.card_le_card contained
    simpa only [List.toFinset_card_of_nodup distinct, Finset.card_range] using cap
  have cap := player.value_difference (fun j => (probabilityAt p j).toRat)
    (fun j => (probabilityAt q j).toRat) action (fun j member =>
      ⟨(probabilityAt_unit (Bool.and_eq_true_iff.mp hp).2 j).2,
        (probabilityAt_unit (Bool.and_eq_true_iff.mp hq).2 j).2, near j (indices j member).1⟩) table
  exact cap.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast small) nonneg)

private theorem clamp_difference (a b : Rat) : |max 0 (min 1 a) - max 0 (min 1 b)| ≤ |a - b| := by
  let δ := |a - b|
  have positive : 0 ≤ δ := abs_nonneg _
  have order (x y : Rat) (h : x ≤ y + δ) : max 0 (min 1 x) ≤ max 0 (min 1 y) + δ := by
    apply max_le
    · exact add_nonneg (le_max_left ..) positive
    · by_cases hy : y ≤ 1
      · rw [min_eq_right hy]
        exact (min_le_right ..).trans (h.trans (add_le_add_left (le_max_right ..) _))
      · rw [min_eq_left (le_of_not_ge hy), max_eq_right (by norm_num : (0 : Rat) ≤ 1)]
        exact (min_le_left ..).trans (le_add_of_nonneg_right positive)
  obtain ⟨below, above⟩ := abs_le.mp (show |a - b| ≤ δ from le_rfl)
  apply abs_le.mpr
  constructor
  · have h := order b a (by linarith)
    linarith
  · have h := order a b (by linarith)
    linarith

private theorem update_difference (g : Game) (valid : g.valid = true) (p q : Profile)
    (hp : mixed g p = true) (hq : mixed g q = true) {δ : Rat} (nonneg : 0 ≤ δ)
    (near : ∀ j < g.players.length, |(probabilityAt p j).toRat - (probabilityAt q j).toRat| ≤ δ)
    (i : Nat) (hi : i < g.players.length) :
    |(onOutput (updateCircuit g) ((updateCircuit g).evaluate p) i).toRat -
      (onOutput (updateCircuit g) ((updateCircuit g).evaluate q) i).toRat| ≤ (lipschitz g : Rat) * δ := by
  rw [updateCircuit_value g valid p hp i hi, updateCircuit_value g valid q hq i hi]
  refine (clamp_difference _ _).trans ?_
  have zero := abs_le.mp (payoff_difference g valid p q hp hq nonneg near i hi false)
  have one := abs_le.mp (payoff_difference g valid p q hp hq nonneg near i hi true)
  have coord := abs_le.mp (near i hi)
  simp only [lipschitz, Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
  apply abs_le.mpr
  unfold adjusted
  rcases zero with ⟨za, zb⟩
  rcases one with ⟨oa, ob⟩
  rcases coord with ⟨ca, cb⟩
  constructor <;> linarith

theorem noViolation (ε : Rational) (g : Game) (valid : g.valid = true)
    (left right : Brouwer.Sample) (axis : Nat)
    (leftOK : left.check (instanceMap (ε, g)) = true) (rightOK : right.check (instanceMap (ε, g)) = true) :
    Brouwer.violatesLipschitz (instanceMap (ε, g)) left right axis = false := by
  by_contra! other
  have isolated : Brouwer.violatesLipschitz (instanceMap (ε, g)) left right axis = true :=
    Bool.eq_true_of_not_eq_false other
  obtain ⟨bound, exceeds⟩ := (Brouwer.violatesLipschitz_iff _ _ _ _ leftOK rightOK).mp isolated
  have axisInside : axis < g.players.length := by
    change axis < (updateCircuit g).outputs.length at bound
    rwa [← updateCircuit_square, updateCircuit_inputs] at bound
  let gap := fun i => |(probabilityAt left.point i).toRat - (probabilityAt right.point i).toRat|
  obtain ⟨j, inside, maximal⟩ := Finset.exists_max_image (Finset.range g.players.length) gap
    ⟨axis, Finset.mem_range.mpr axisInside⟩
  have sized : j < (instanceMap (ε, g)).circuit.inputs.length := by
    change j < (updateCircuit g).inputs.length
    rw [updateCircuit_inputs]
    exact Finset.mem_range.mp inside
  have upper := update_difference g valid left.point right.point (sample_mixed leftOK) (sample_mixed rightOK)
    (abs_nonneg _) (fun k hk => maximal k (Finset.mem_range.mpr hk)) axis axisInside
  exact (not_lt_of_ge upper) (exceeds j sized)

end TFNP.GraphicalGameToBrouwer
