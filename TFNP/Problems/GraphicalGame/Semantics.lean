import TFNP.Problems.GraphicalGame.Specification
import TFNP.Data.GraphicalGame.Evaluation
import TFNP.Data.GraphicalGame.Validity

/-! # Mathematical interpretation of checked graphical-game equilibria -/

namespace TFNP.GraphicalGame

open Polymatrix (InUnit)

/-- For action-one probability `p`, the first and second inequalities
correspond to deviations to action zero and action one, respectively. -/
def Equilibrium.holds (kind : Equilibrium) (ε p zero one : Rat) : Prop :=
  match kind with
  | .nash => p * (zero - one) ≤ ε ∧ (1 - p) * (one - zero) ≤ ε
  | .wellSupported => (0 < p → zero - one ≤ ε) ∧ (p < 1 → one - zero ≤ ε)

theorem nashAt_iff {ε p zero one : Rational} (hε : 0 < ε.denominator)
    (hp : 0 < p.denominator) (hz : 0 < zero.denominator) (ho : 0 < one.denominator) :
    nashAt ε p zero one = true ↔ Equilibrium.holds .nash ε.toRat p.toRat zero.toRat one.toRat := by
  unfold nashAt Equilibrium.holds
  rw [Bool.and_eq_true,
    Rational.le_iff_of_pos (Rational.mulRaw_pos hp (Rational.subRaw_pos hz ho)) hε,
    Rational.le_iff_of_pos (Rational.mulRaw_pos (Rational.subRaw_pos (by decide) hp)
      (Rational.subRaw_pos ho hz)) hε,
    Rational.mulRaw_toRat, Rational.mulRaw_toRat, Rational.subRaw_toRat hz ho,
    Rational.subRaw_toRat ho hz, Rational.subRaw_toRat (by decide) hp, Rational.toRat_one]

theorem wellSupportedAt_iff {ε p zero one : Rational} (hε : 0 < ε.denominator)
    (hp : 0 < p.denominator) (hz : 0 < zero.denominator) (ho : 0 < one.denominator) :
    wellSupportedAt ε p zero one = true ↔
      Equilibrium.holds .wellSupported ε.toRat p.toRat zero.toRat one.toRat := by
  unfold wellSupportedAt Equilibrium.holds
  rw [Bool.and_eq_true, Bool.or_eq_true, Bool.or_eq_true,
    Rational.le_iff_of_pos (by decide : 0 < Rational.one.denominator) hp,
    Rational.le_iff_of_pos hp (by decide : 0 < Rational.zero.denominator),
    Rational.le_iff_of_pos (Rational.subRaw_pos ho hz) hε,
    Rational.le_iff_of_pos (Rational.subRaw_pos hz ho) hε,
    Rational.subRaw_toRat ho hz, Rational.subRaw_toRat hz ho, Rational.toRat_zero, Rational.toRat_one]
  simp only [← not_lt]
  tauto

theorem checkPayoffs_iff (kind : Equilibrium) {ε p zero one : Rational}
    (hε : 0 < ε.denominator) (hp : 0 < p.denominator) (hz : 0 < zero.denominator)
    (ho : 0 < one.denominator) :
    checkPayoffs kind ε p zero one = true ↔ kind.holds ε.toRat p.toRat zero.toRat one.toRat := by
  cases kind
  · exact nashAt_iff hε hp hz ho
  · exact wellSupportedAt_iff hε hp hz ho

theorem checkPlayer_iff {kind : Equilibrium} {ε : Rational} {p : Profile} {player : Player} {index : Nat}
    (hε : 0 < ε.denominator) (mixed : p.all Polymatrix.Rational.probability = true)
    (valid : player.table.valid player.neighbors.length = true) :
    checkPlayer kind ε p player index = true ↔
      kind.holds ε.toRat (probabilityAt p index).toRat
        (player.value (fun j => (probabilityAt p j).toRat) false)
        (player.value (fun j => (probabilityAt p j).toRat) true) := by
  have hp := (probabilityAt_unit mixed index).1
  have hz := player.score_correct p false valid mixed
  have ho := player.score_correct p true valid mixed
  rw [checkPlayer, checkPayoffs_iff kind hε hp hz.1 ho.1, hz.2, ho.2]

def IsEquilibrium (kind : Equilibrium) (ε : Rat) (g : Game) (p : Nat → Rat) : Prop :=
  ∀ i (hi : i < g.players.length),
    kind.holds ε (p i) (g.players[i].value p false) (g.players[i].value p true)

set_option maxHeartbeats 1000000 in
theorem check_iff {kind : Equilibrium} {ε : Rational} {g : Game} {p : Profile}
    (hε : 0 < ε.denominator) (valid : g.valid = true) :
    check kind ε g p = true ↔
      (mixed g p = true ∧ p.all (fun q => q.encodedLength ≤ answerCap ε g) = true) ∧
        IsEquilibrium kind ε.toRat g (fun i => (probabilityAt p i).toRat) := by
  simp only [check, Bool.and_eq_true, List.all_eq_true, decide_eq_true hε, true_and]
  refine and_congr_right fun ⟨mixedProfile, _⟩ => ?_
  have probs := (Bool.and_eq_true_iff.mp mixedProfile).2
  have tableValid i hi := ((Player.valid_iff _ _ _).mp ((g.valid_player_iff.mp valid) i hi)).2.2
  refine ⟨fun accepted i hi => ?_, fun accepted entry member => ?_⟩
  · have member : (g.players[i], i) ∈ g.players.zipIdx 0 :=
      List.mem_zipIdx_iff_getElem?.mpr (List.getElem?_eq_getElem hi)
    exact (checkPlayer_iff (kind := kind) (ε := ε) (p := p) (player := g.players[i])
      (index := i) hε probs (tableValid i hi)).mp (accepted (g.players[i], i) member)
  · rcases entry with ⟨player, i⟩
    obtain ⟨hi, eq⟩ := List.getElem?_eq_some_iff.mp (List.mem_zipIdx_iff_getElem?.mp member)
    change g.players[i] = player at eq
    change checkPlayer kind ε p player i = true
    rw [← eq]
    exact (checkPlayer_iff (kind := kind) (ε := ε) (p := p) (player := g.players[i])
      (index := i) hε probs (tableValid i hi)).mpr (accepted i hi)

end TFNP.GraphicalGame
