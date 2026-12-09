import TFNP.Data.Polymatrix.Probability

/-!
# Two-action polymatrix payoffs

An edge stores each player's matrix from that player's perspective. The
first index is the player's own action, and the second is the neighbor's.
A probability always denotes the weight on action one.
-/

namespace TFNP.Polymatrix

open PTime.Encoding

structure Matrix₂ where
  zeroZero : Rational
  zeroOne : Rational
  oneZero : Rational
  oneOne : Rational
  deriving Repr, DecidableEq, BinaryEncoding

namespace Matrix₂

def zero : Matrix₂ := ⟨Rational.zero, Rational.zero, Rational.zero, Rational.zero⟩

def entry (m : Matrix₂) (own neighbor : Bool) : Rational :=
  match own, neighbor with
  | false, false => m.zeroZero
  | false, true => m.zeroOne
  | true, false => m.oneZero
  | true, true => m.oneOne

def expected (m : Matrix₂) (own : Bool) (p : Rat) : Rat :=
  (1 - p) * (m.entry own false).toRat + p * (m.entry own true).toRat

def gain (m : Matrix₂) (p : Rat) : Rat :=
  m.expected true p - m.expected false p

theorem zero_gain (p : Rat) : zero.gain p = 0 := by
  simp [gain, expected, zero, entry, Rational.zero, Rational.toRat]

end Matrix₂

structure Edge₂ where
  left : Nat
  right : Nat
  leftPayoff : Matrix₂
  rightPayoff : Matrix₂
  deriving Repr, DecidableEq, BinaryEncoding

structure TwoActionGame where
  players : List Unit
  edges : List Edge₂
  deriving Repr, DecidableEq, BinaryEncoding

namespace Edge₂

def gain (edge : Edge₂) (p : Nat → Rat) (player : Nat) : Rat :=
  if player == edge.left then edge.leftPayoff.gain (p edge.right)
  else if player == edge.right then edge.rightPayoff.gain (p edge.left)
  else 0

/-- Orient an interaction from the output to its input when the input
player's payoff is identically zero. -/
def incentive (output input : Nat) (m : Matrix₂) : Edge₂ :=
  ⟨output, input, m, Matrix₂.zero⟩

/-- One player's payoff contribution at a pure action profile. -/
def payoff (edge : Edge₂) (actions : Nat → Bool) (player : Nat) : Rat :=
  if player == edge.left then (edge.leftPayoff.entry (actions player) (actions edge.right)).toRat
  else if player == edge.right then (edge.rightPayoff.entry (actions player) (actions edge.left)).toRat
  else 0

theorem incentive_payoff (output input player : Nat) (m : Matrix₂) (actions : Nat → Bool) :
    (incentive output input m).payoff actions player =
      if player == output then (m.entry (actions player) (actions input)).toRat else 0 := by
  have zeroEntry (a b : Bool) : (Matrix₂.zero.entry a b).toRat = 0 := by
    cases a <;> cases b <;> rfl
  simp only [incentive, payoff, zeroEntry, ite_self]

theorem incentive_gain (output input player : Nat) (m : Matrix₂) (p : Nat → Rat) :
    (incentive output input m).gain p player = if player == output then m.gain (p input) else 0 := by
  simp only [incentive, gain, Matrix₂.zero_gain, ite_self]

end Edge₂

def Edge₂.incident (e : Edge₂) (i : Nat) : Bool :=
  i == e.left || i == e.right

def TwoActionGame.degree (g : TwoActionGame) (i : Nat) : Nat :=
  g.edges.countP (fun e => e.incident i)

/-- Every interaction refers to players in the game. -/
def TwoActionGame.EndpointsInBounds (g : TwoActionGame) : Prop :=
  ∀ e ∈ g.edges, e.left < g.players.length ∧ e.right < g.players.length

def TwoActionGame.gain (g : TwoActionGame) (p : Nat → Rat) (i : Nat) : Rat :=
  (g.edges.map fun edge => edge.gain p i).sum

def TwoActionGame.payoff (g : TwoActionGame) (actions : Nat → Bool) (i : Nat) : Rat :=
  (g.edges.map fun edge => edge.payoff actions i).sum

/-- Normalization is on total payoff per player across all pure profiles.
A player with constant payoff has payoff zero. -/
def TwoActionGame.Normalized (g : TwoActionGame) : Prop :=
  ∀ i < g.players.length,
    (∀ actions, 0 ≤ g.payoff actions i ∧ g.payoff actions i ≤ 1) ∧
    (∃ actions, g.payoff actions i = 0) ∧
    ((∃ actions, g.payoff actions i = 1) ∨ ∀ actions, g.payoff actions i = 0)

/-- Each supported action is within the additive error of the other action. -/
def WellSupported (ε p gain : Rat) : Prop :=
  (0 < p → -gain ≤ ε) ∧ (p < 1 → gain ≤ ε)

/-- Add the payoff gain and project back to the interval of valid
probabilities. This uses only piecewise-linear operations. -/
def clippedUpdate (p gain : Rat) : Rat := max 0 (min 1 (p + gain))

theorem clippedUpdate_fixed_iff {p gain : Rat} (bounded : InUnit p) :
    clippedUpdate p gain = p ↔ WellSupported 0 p gain := by
  obtain ⟨pLow, pHigh⟩ := bounded
  by_cases atZero : p = 0
  · subst p
    simp only [clippedUpdate, zero_add, max_eq_left_iff, WellSupported, lt_self_iff_false,
      false_implies, true_and]
    constructor
    · intro h _
      by_contra hn
      have pp := lt_of_not_ge hn
      have lt : 0 < min 1 gain := lt_min (by norm_num) pp
      exact not_lt_of_ge h lt
    · intro h
      exact (min_le_right _ _).trans (h (by norm_num))
  · by_cases atOne : p = 1
    · subst p
      simp only [WellSupported, lt_self_iff_false, false_implies, and_true]
      constructor
      · intro h _
        by_contra hn
        have less : 1 + gain < 1 := by linarith
        have below : clippedUpdate 1 gain < 1 := by
          apply max_lt (by norm_num)
          exact (min_le_right _ _).trans_lt less
        linarith
      · intro h
        have adj := h (by norm_num)
        have up : 1 ≤ 1 + gain := by linarith
        simp [clippedUpdate, min_eq_left up]
    · have pos := lt_of_le_of_ne pLow (Ne.symm atZero)
      have belowOne := lt_of_le_of_ne pHigh atOne
      constructor
      · intro fixed
        have upper : p + gain < 1 := by
          by_contra h
          have h' := le_of_not_gt h
          unfold clippedUpdate at fixed
          rw [min_eq_left h', max_eq_right (by norm_num : (0 : Rat) ≤ 1)] at fixed
          exact atOne fixed.symm
        have lower : 0 ≤ p + gain := by
          by_contra h
          have h' := le_of_lt (lt_of_not_ge h)
          unfold clippedUpdate at fixed
          rw [min_eq_right upper.le, max_eq_left h'] at fixed
          exact atZero fixed.symm
        unfold clippedUpdate at fixed
        rw [min_eq_right upper.le, max_eq_right lower] at fixed
        have eq : gain = 0 := by linarith
        simp [WellSupported, eq]
      · intro supported
        have up := supported.2 belowOne
        have down := supported.1 pos
        have eq : gain = 0 := by linarith
        simp [clippedUpdate, eq, min_eq_right pHigh, max_eq_right pLow]

/-- A fixed profile provides an additive well-supported equilibrium for
every nonnegative tolerance. -/
theorem TwoActionGame.fixed_supported (g : TwoActionGame) (p : Nat → Rat) {ε : Rat}
    (nonnegative : 0 ≤ ε)
    (bounded : ∀ i < g.players.length, InUnit (p i))
    (fixed : ∀ i < g.players.length, clippedUpdate (p i) (g.gain p i) = p i) :
    ∀ i < g.players.length, WellSupported ε (p i) (g.gain p i) := by
  intro i hi
  have exactSupport := (clippedUpdate_fixed_iff (bounded i hi)).mp (fixed i hi)
  exact ⟨fun h => (exactSupport.1 h).trans nonnegative, fun h => (exactSupport.2 h).trans nonnegative⟩

end TFNP.Polymatrix
