import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GatePayoffs

/-! # The common mixer stake dominates both ordinary interactions -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame

open Caterpillar RegisterProgram Polymatrix

private theorem abs_toRat_le (q : Rational) : |q.toRat| ≤ (q.numerator.natAbs : Rat) := by
  obtain ⟨num, den⟩ := q
  have mag : |(num : Rat)| = (num.natAbs : Rat) := by
    cases num <;> simp
    rename_i n
    rw [abs_of_nonpos (show -1 + -(n : Rat) ≤ 0 by linarith [Nat.cast_nonneg (α := Rat) n])]
    ring
  rw [Rational.toRat_eq_div, abs_div]
  change |(num : Rat)| / |(den : Rat)| ≤ _
  rw [mag, abs_of_nonneg (by positivity : (0 : Rat) ≤ den)]
  by_cases empty : den = 0
  · subst den
    simp
  · have denOne : (1 : Rat) ≤ den := by exact_mod_cast (show 1 ≤ den by omega)
    have denPos : (0 : Rat) < den := by linarith
    rw [div_le_iff₀ denPos]
    exact le_mul_of_one_le_right (by positivity) denOne

private theorem atom_abs_le (a i : Nat) : |(atom a i).toRat| ≤ 1 := by
  unfold atom
  rw [indicator_toRat]
  split <;> norm_num

private theorem coefficient_abs_le (gate : Gate) (a : Nat) :
    |(gateCoefficient gate a).toRat| ≤ gateBound gate := by
  cases gate with
  | constant v =>
    rw [gateCoefficient, Rational.mulRaw_toRat, abs_mul]
    have const : (⟨1, 10⟩ : Rational).toRat = 1 / 10 := by norm_num [Rational.toRat_eq_div]
    rw [const, abs_of_nonneg (show (0 : Rat) ≤ 1 / 10 by norm_num)]
    simp only [gateBound, Nat.cast_add, Nat.cast_one]
    linarith [abs_toRat_le v, abs_nonneg v.toRat]
  | copy i =>
    exact (atom_abs_le a i).trans (by norm_num [gateBound])
  | add i j =>
    rw [gateCoefficient, Rational.addRaw_toRat (atom_positive _ _) (atom_positive _ _)]
    change |(atom a i).toRat + (atom a j).toRat| ≤ 2
    exact (abs_add_le ..).trans (by linarith [atom_abs_le a i, atom_abs_le a j])
  | sub i j =>
    rw [gateCoefficient, Rational.subRaw_toRat (atom_positive _ _) (atom_positive _ _)]
    change |(atom a i).toRat - (atom a j).toRat| ≤ 2
    have h := abs_add_le (atom a i).toRat (-(atom a j).toRat)
    rw [← sub_eq_add_neg, abs_neg] at h
    exact h.trans (by linarith [atom_abs_le a i, atom_abs_le a j])
  | scale v i =>
    rw [gateCoefficient, Rational.mulRaw_toRat, abs_mul]
    have bound := mul_le_of_le_one_right (abs_nonneg v.toRat) (atom_abs_le a i)
    exact bound.trans ((abs_toRat_le v).trans (by simp [gateBound]))

private theorem gateRule_bound (step : Step) (first last : Bool) (r : Nat) :
    gateBound (gateRule step first last r).operation ≤ max 2 (gateBound step.gate) := by
  unfold gateRule
  split
  · simp only [Step.gateAt]
    split
    · exact le_max_right ..
    · exact le_max_left ..
  · exact le_max_left ..

private theorem bound_step_of_mem (p : Program) (step : Step) (present : step ∈ p) :
    max 2 (gateBound step.gate) ≤ payoffsBound p := by
  have h : gateBound step.gate ≤ (p.map fun st => gateBound st.gate).sum :=
    List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.mpr ⟨step, present, rfl⟩)
  unfold payoffsBound
  omega

private theorem step_entries_bounded (step : Step) (first last onRight : Bool) (a c : Nat) :
    |(variablePayoff (gateRule step first last (register c)) onRight a c).toRat| ≤ 1 ∧
    |(constraintPayoff (gateRule step first last (register c)) onRight c a).toRat| ≤
      max 2 (gateBound step.gate) := by
  constructor
  · unfold variablePayoff
    rw [indicator_toRat]
    split <;> norm_num
  · unfold constraintPayoff
    split
    · rw [indicator_toRat]
      split <;> simp
    · split
      · simp
      · exact (coefficient_abs_le _ _).trans
          (by exact_mod_cast (gateRule_bound step first last (register c)))

private theorem stepSpine_bound (p : Program) (step : Step) (present : step ∈ p)
    (first last : Bool) (link : Link) (mem : link ∈ stepLinks (mixerInteraction (mixerStake p), step, first, last))
    (a b : Action) :
    |(link.spine.left.entry a b).toRat| ≤ payoffsBound p ∧
      |(link.spine.right.entry a b).toRat| ≤ payoffsBound p := by
  have gate := bound_step_of_mem p step present
  have gateRat : (↑(max 2 (gateBound step.gate)) : Rat) ≤ payoffsBound p := by exact_mod_cast gate
  have one : (1 : Rat) ≤ payoffsBound p := by
    have h : 2 ≤ payoffsBound p := (le_max_left ..).trans gate
    exact_mod_cast (show 1 ≤ payoffsBound p by omega)
  simp only [stepLinks, List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl
  · unfold variableToConstraint
    rw [matrix, table_entry _ _ _ _ _ (by simp) (by simp),
      matrix, table_entry _ _ _ _ _ (by simp) (by simp)]
    simp only [List.getElem_range]
    exact ⟨(step_entries_bounded step first last false a b).1.trans one,
      (step_entries_bounded step first last false b a).2.trans gateRat⟩
  · unfold constraintToVariable
    rw [matrix, table_entry _ _ _ _ _ (by simp) (by simp),
      matrix, table_entry _ _ _ _ _ (by simp) (by simp)]
    simp only [List.getElem_range]
    exact ⟨(step_entries_bounded step first last true b a).2.trans gateRat,
      (step_entries_bounded step first last true a b).1.trans one⟩

theorem links_entries (p : Program) (i : Nat) (hi : i < (links p).length) (a b : Action) :
    let link := (links p)[i]?.getD default
    link.branch = mixerInteraction (mixerStake p) ∧
      |(link.spine.left.entry a b).toRat| ≤ payoffsBound p ∧
      |(link.spine.right.entry a b).toRat| ≤ payoffsBound p := by
  let mixer := mixerInteraction (mixerStake p)
  have aux (rest : Program) (subset : ∀ step ∈ rest, step ∈ p) (first : Bool)
      (link : Link) (member : link ∈ linksFrom mixer first rest) :
      link.branch = mixer ∧
        |(link.spine.left.entry a b).toRat| ≤ payoffsBound p ∧
        |(link.spine.right.entry a b).toRat| ≤ payoffsBound p := by
    induction rest generalizing first with
    | nil => simp [linksFrom] at member
    | cons step tail ih =>
      refine (List.mem_append.mp member).elim (fun pair => ?_) (fun rest => ?_)
      · refine ⟨?_, stepSpine_bound p step (subset step (List.mem_cons_self ..)) first tail.isEmpty link pair a b⟩
        simp only [stepLinks, List.mem_cons, List.not_mem_nil, or_false] at pair
        rcases pair with rfl | rfl <;> rfl
      · exact ih (fun st h => subset st (List.mem_cons_of_mem _ h)) false rest
  rw [List.getElem?_eq_getElem hi, Option.getD_some]
  have member := List.getElem_mem hi
  change (links p)[i] ∈ (⟨idleInteraction, mixer⟩ :: linksFrom mixer true p) at member
  rcases List.mem_cons.mp member with h | h
  · rw [h]
    simp [mixer, idleInteraction, PayoffMatrix.entry]
  · exact aux p (fun _ h => h) true _ h

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.GateGame
