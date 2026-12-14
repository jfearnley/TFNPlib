import TFNP.Reductions.GraphicalGameToBrouwer.Construction
import TFNP.Data.GraphicalGame.CircuitSemantics

/-! # The best-response map computes a clamped payoff difference -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame RationalCircuit ContinuousLocalOpt

theorem updateCircuit_inputs (g : Game) : (updateCircuit g).inputs.length = g.players.length := by
  simp only [updateCircuit, scoreCircuit, List.length_map]

private theorem updates_output {ports values : Nat → Rat} {fresh player : Nat}
    {pins : List (Nat × Nat)} (eval : Evaluated ports values fresh (updates fresh player pins))
    (i : Nat) (hi : i < pins.length) :
    values (fresh + 2 * i + 1) =
      values (player + i) + (values pins[i].2 - values pins[i].1) := by
  induction pins generalizing fresh player i with
  | nil => simp at hi
  | cons pair tail ih =>
    obtain ⟨low, high⟩ := pair
    cases i with
    | zero =>
      have diff : values fresh = values high - values low := by
        simpa only [updates, Nat.add_zero, List.getElem_cons_zero, Gate.eval]
          using eval 0 (by simp [updates])
      have result : values (fresh + 1) = values player + values fresh :=
        eval 1 (by simp [updates])
      simpa only [Nat.mul_zero, Nat.add_zero, List.getElem_cons_zero, diff] using result
    | succ i =>
      change Evaluated ports values fresh
        ([.sub high low, .add player fresh] ++ updates (fresh + 2) (player + 1) tail) at eval
      have eq := ih eval.append.2 i (by simpa only [List.length_cons, Nat.succ_lt_succ_iff] using hi)
      rw [show fresh + 2 * (i + 1) + 1 = fresh + 2 + 2 * i + 1 by omega,
        show player + (i + 1) = player + 1 + i by omega]
      exact eq

def adjusted (player : Player) (p : Nat → Rat) (i : Nat) : Rat :=
  p i + (player.value p true - player.value p false)

theorem updateCircuit_value (g : Game) (valid : g.valid = true) (p : Profile)
    (mixedProfile : mixed g p = true) (i : Nat) (hi : i < g.players.length) :
    (onOutput (updateCircuit g) ((updateCircuit g).evaluate p) i).toRat =
      max 0 (min 1 (adjusted g.players[i] (fun j => (probabilityAt p j).toRat) i)) := by
  let c := updateCircuit g
  let scorePart := scoreCircuit g
  let base := scorePart.gates.length
  let pins := (bank g.players.length g.players).pins
  let ports := fun j => (read p j).toRat
  let values := fun j => (read (c.evaluate p) j).toRat
  have eval : Evaluated ports values 0 (scorePart.gates ++ updates base 0 pins) :=
    c.evaluated p (updateCircuit_valid g valid)
      ((updateCircuit_inputs g).trans (mixed_width mixedProfile).symm)
      (List.all_eq_true.mpr (mixed_valid mixedProfile))
  obtain ⟨scores, suffixEval⟩ := eval.append
  have inputs : Evaluated ports values 0 (inputGates g.players.length) := by
    change Evaluated ports values 0 (inputGates g.players.length ++ _) at scores
    exact scores.append.1
  have length : i < pins.length := by simpa only [pins, bank_pins_length]
  have wires := scorePins_values g valid scores i hi
  change values (pins[i]?.getD (0, 0)).1 = _ ∧ values (pins[i]?.getD (0, 0)).2 = _ at wires
  rw [List.getElem?_eq_getElem length, Option.getD_some] at wires
  have sum := updates_output (by simpa only [Nat.zero_add] using suffixEval) i length
  have outputWire : c.outputs[i]?.getD 0 = base + 2 * i + 1 := by
    simp only [c, updateCircuit, base, scorePart, List.getElem?_map, List.getElem?_range hi,
      Option.map_some, Option.getD_some]
  rw [onOutput, clamp_eq ((Rational.valid_iff _).mp (c.evaluated_read_valid p _)).1, outputWire]
  change max 0 (min 1 (values (base + 2 * i + 1))) = _
  rw [sum, Nat.zero_add, inputGates_evaluated _ inputs i hi, wires.1, wires.2]
  rfl

private theorem updates_weight {weights : Nat → Nat} {fresh player bound : Nat}
    {pins : List (Nat × Nat)} (h : Weighed weights fresh (updates fresh player pins))
    (atPlayer : ∀ j < pins.length, weights (player + j) ≤ bound)
    (atPin : ∀ pair ∈ pins, weights pair.1 ≤ bound ∧ weights pair.2 ≤ bound) :
    ∀ i < (updates fresh player pins).length, weights (fresh + i) ≤ bound := by
  induction pins generalizing fresh player with
  | nil => intro i hi; simp [updates] at hi
  | cons pair rest ih =>
    obtain ⟨low, high⟩ := pair
    change Weighed weights fresh
      ([.sub high low, .add player fresh] ++ updates (fresh + 2) (player + 1) rest) at h
    obtain ⟨head, tail⟩ := h.append
    have pinsBound := atPin (low, high) List.mem_cons_self
    have playerBound : weights player ≤ bound := by simpa only [Nat.add_zero] using atPlayer 0 (by simp)
    have w0 : weights fresh ≤ bound := by
      have eq : weights (fresh + 0) = max (weights high) (weights low) := head 0 (by change 0 < 2; decide)
      rw [Nat.add_zero] at eq
      exact eq.le.trans (max_le pinsBound.2 pinsBound.1)
    have w1 : weights (fresh + 1) ≤ bound := by
      have eq : weights (fresh + 1) = max (weights player) (weights fresh) := head 1 (by change 1 < 2; decide)
      exact eq.le.trans (max_le playerBound w0)
    intro i hi
    by_cases iz : i = 0
    · simpa only [iz, Nat.add_zero] using w0
    by_cases io : i = 1
    · simpa only [io] using w1
    simp only [updates_length, List.length_cons] at hi
    rw [show fresh + i = fresh + 2 + (i - 2) by omega]
    apply ih tail
    · intro j hj
      rw [Nat.add_right_comm]
      exact atPlayer (j + 1) (by simpa only [List.length_cons, Nat.succ_lt_succ_iff])
    · exact fun pin member => atPin pin (List.mem_cons_of_mem _ member)
    · rw [updates_length]
      omega

theorem updateCircuit_weights (g : Game) (valid : g.valid = true) :
    let c := updateCircuit g
    c.checkWeights (evaluateWeights [] c.gates) = true := by
  let c := updateCircuit g
  let base := (scoreCircuit g).gates.length
  let pins := (bank g.players.length g.players).pins
  let w := readWeight (evaluateWeights [] c.gates)
  have good := updateCircuit_valid g valid
  have weighed : Weighed w 0 c.gates := by
    intro i hi
    simpa only [Nat.zero_add] using c.evaluatedWeight good hi
  change Weighed w 0 ((scoreCircuit g).gates ++ updates base 0 pins) at weighed
  obtain ⟨scores, update⟩ := weighed.append
  have first := scoreCircuit_weighed_le g valid scores
  have baseEnough : g.players.length ≤ base := by
    simp only [base, scoreCircuit, List.length_append, inputGates_length]
    exact Nat.le_add_right ..
  have second := updates_weight (by simpa only [Nat.zero_add] using update)
    (fun j hj => by
      simp only [pins, bank_pins_length] at hj
      simpa only [Nat.zero_add] using first j (hj.trans_le baseEnough))
    (fun pair member => by
      have bounds : pair.1 < base ∧ pair.2 < base := by
        simpa only [base, scoreCircuit, List.length_append, inputGates_length]
          using bank_pins_bounded g.players.length g.players pair member
      exact ⟨first pair.1 bounds.1, first pair.2 bounds.2⟩)
  have length : c.gates.length = base + (updates base 0 pins).length := List.length_append
  refine c.checkWeights_evaluated good (fun i hi => ?_)
  have bound : w i ≤ base + 1 := by
    by_cases early : i < base
    · exact first i early
    · rw [show i = base + (i - base) by omega]
      have tailLength : (updates (scoreCircuit g).gates.length 0 pins).length = (updates base 0 pins).length := rfl
      exact second (i - base) (by rw [tailLength]; omega)
  exact bound.trans ((show base + 1 ≤ c.gates.length + 1 by omega).trans
    (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))

theorem precision_pos (ε : Rational) (g : Game) : 0 < precision ε g := by
  unfold precision
  positivity

theorem mesh_pos (ε : Rational) (g : Game) : 0 < (instanceMap (ε, g)).mesh :=
  Nat.mul_pos (by omega) (precision_pos ε g)

theorem epsilon_value (ε : Rational) (g : Game) :
    (instanceMap (ε, g)).epsilon.toRat = 1 / (precision ε g : Rat) := by
  rw [Rational.toRat_eq_div]
  rfl

theorem instanceMap_valid (ε : Rational) (g : Game) (valid : g.valid = true) :
    (instanceMap (ε, g)).valid = true := by
  simp only [Brouwer.Instance.valid, Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq]
  refine ⟨⟨⟨⟨⟨updateCircuit_weights g valid, updateCircuit_square g⟩, mesh_pos ε g⟩,
    precision_pos ε g⟩, by change (0 : Int) < 1; decide⟩, ?_⟩
  let left : Rational := ⟨Int.ofNat (lipschitz g + 2), (instanceMap (ε, g)).mesh⟩
  change left.le (instanceMap (ε, g)).epsilon = true
  apply (Rational.le_iff_of_pos (mesh_pos ε g) (precision_pos ε g)).mpr
  rw [epsilon_value, Rational.toRat_eq_div]
  change (((lipschitz g + 2 : Nat) : Int) : Rat) / (((lipschitz g + 2) * precision ε g : Nat) : Rat) ≤ _
  push_cast
  have first : (0 : Rat) ≠ (lipschitz g : Rat) + 2 := by positivity
  nth_rw 1 [← mul_one ((lipschitz g : Rat) + 2)]
  rw [mul_div_mul_left _ _ first.symm]

end TFNP.GraphicalGameToBrouwer
