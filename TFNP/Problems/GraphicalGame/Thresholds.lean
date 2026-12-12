import TFNP.Problems.GraphicalGame.Semantics

/-! # Uniform Nash and pure well-supported profiles at the thresholds -/

namespace TFNP.GraphicalGame

private def half : Rational := ⟨1, 2⟩

def thresholdProfile (input : Equilibrium × Game) : Profile :=
  List.replicate input.2.players.length (match input.1 with
    | .nash => half
    | .wellSupported => Rational.zero)

ptime_compile thresholdProfile

private theorem half_toRat : half.toRat = 1 / 2 := by
  rw [Rational.toRat_eq_div]
  norm_num [half]

private theorem chosen_value (kind : Equilibrium) (g : Game) (i : Nat) (hi : i < g.players.length) :
    (probabilityAt (thresholdProfile (kind, g)) i).toRat =
      match kind with
      | .nash => 1 / 2
      | .wellSupported => 0 := by
  cases kind <;> simp [thresholdProfile, probabilityAt, Polymatrix.probabilityAt, hi, half_toRat,
    Rational.toRat_zero]

theorem thresholdProfile_correct (kind : Equilibrium) (ε : Rational) (den : 0 < ε.denominator)
    (above : (match kind with | .nash => 1 / 2 | .wellSupported => 1) ≤ ε.toRat)
    (g : Game) (valid : g.valid = true) :
    check kind ε g (thresholdProfile (kind, g)) = true := by
  let q := match kind with | .nash => half | .wellSupported => Rational.zero
  let p := thresholdProfile (kind, g)
  have probabilities : Polymatrix.Rational.probability q = true := by
    apply (Polymatrix.Rational.probability_iff _).mpr
    cases kind
    · exact ⟨(Rational.valid_iff _).mpr ⟨by decide, by simp [q, half]⟩, by
        norm_num [q, half_toRat, Polymatrix.InUnit]⟩
    · exact ⟨(Rational.valid_iff _).mpr ⟨by decide, by simp [q, Rational.zero]⟩, by
        norm_num [q, Rational.toRat_zero, Polymatrix.InUnit]⟩
  have mixedProfile : mixed g p = true := by
    change mixed g (List.replicate g.players.length q) = true
    simp [mixed, probabilities]
  have enough : 256 ≤ answerCap ε g := by
    unfold answerCap
    exact (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans
      ((Nat.le_mul_of_pos_right _ (Nat.succ_pos _)).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)))
  have size : q.encodedLength ≤ 256 := by
    cases kind
    · change 4 + 2 * Rational.bitCount 1 + 2 * Rational.bitCount 2 ≤ 256
      have b0 : Rational.bitCount 0 = 0 := by rw [Rational.bitCount]; rfl
      have b1 : Rational.bitCount 1 = 1 := by rw [Rational.bitCount]; simpa using b0
      have b2 : Rational.bitCount 2 = 2 := by rw [Rational.bitCount]; simpa using b1
      rw [b1, b2]
      decide
    · change 4 + 2 * Rational.bitCount 0 + 2 * Rational.bitCount 1 ≤ 256
      have b0 : Rational.bitCount 0 = 0 := by rw [Rational.bitCount]; rfl
      have b1 : Rational.bitCount 1 = 1 := by rw [Rational.bitCount]; simpa using b0
      rw [b0, b1]
      decide
  apply (check_iff den valid).mpr
  refine ⟨⟨mixedProfile, ?_⟩, ?_⟩
  · change (List.replicate g.players.length q).all _ = true
    exact List.all_eq_true.mpr (fun r member =>
      List.eq_of_mem_replicate member ▸ decide_eq_true (size.trans enough))
  · intro i hi
    let profile := fun j => (probabilityAt p j).toRat
    let player := g.players[i]
    have unit (action : Bool) : Polymatrix.InUnit (player.value profile action) := by
      have form := (player.valid_iff g.players.length i).mp (g.valid_player_iff.mp valid i hi)
      apply player.table.value_unit (player.neighbors.map profile) action
      · simpa only [List.length_map] using form.2.2
      · intro probability member
        obtain ⟨j, _, rfl⟩ := List.mem_map.mp member
        exact (probabilityAt_unit (Bool.and_eq_true_iff.mp mixedProfile).2 j).2
    have zero := unit false
    have one := unit true
    have value := chosen_value kind g i hi
    change kind.holds ε.toRat (profile i) (player.value profile false) (player.value profile true)
    change profile i = _ at value
    rw [value]
    cases kind
    · change (1 / 2 : Rat) ≤ ε.toRat at above
      constructor <;> linarith [zero.1, zero.2, one.1, one.2]
    · change (1 : Rat) ≤ ε.toRat at above
      constructor
      · intro impossible
        exact (lt_irrefl 0 impossible).elim
      · intro _
        linarith [one.2, zero.1]

end TFNP.GraphicalGame
