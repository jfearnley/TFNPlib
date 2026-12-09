import TFNP.Problems.PureCircuit
import TFNP.Data.Polymatrix.TwoAction

/-!
# Payoff inequalities for the PureCircuit gates

Probabilities are for action one. The gain is the expected payoff of
action one minus that of action zero. A gain greater than the permitted
error excludes action zero from the support. The analogous negative gain
excludes action one.

## References

Deligkas, Fearnley, Hollender and Melissourgos, the NOT, AND and PURIFY
payoff matrices in the proof of Theorem 4.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE

open PureCircuit Polymatrix
deriving instance ReflBEq, LawfulBEq for Value

def decode (p : Rat) : Value :=
  if p = 0 then .zero else if p = 1 then .one else .indeterminate

theorem forceZero {ε p gain : Rat} (bounded : InUnit p)
    (support : WellSupported ε p gain) (gap : ε < -gain) : p = 0 :=
  le_antisymm (le_of_not_gt fun h => not_lt_of_ge (support.1 h) gap) bounded.1

theorem forceOne {ε p gain : Rat} (bounded : InUnit p)
    (support : WellSupported ε p gain) (gap : ε < gain) : p = 1 :=
  le_antisymm bounded.2 (le_of_not_gt fun h => not_lt_of_ge (support.2 h) gap)

/-- Against input probability `p`, the payoffs of zero and one are
`p` and `1-p`. -/
def notGain (p : Rat) : Rat := (1 - p) - p

/-- Each of the two edges pays one half for matching a zero and one sixth
for matching a one. -/
def andGain (p q : Rat) : Rat := (p / 6 + q / 6) - ((1 - p) / 2 + (1 - q) / 2)

def purifyLeftGain (p : Rat) : Rat := p - (1 - p) / 3

def purifyRightGain (p : Rat) : Rat := p / 3 - (1 - p)

theorem not_gate {ε p out : Rat} (threshold : ε < 1 / 3) (bounded : InUnit out)
    (support : WellSupported ε out (notGain p)) :
    Gate.acceptsNot (decode p) (decode out) = true := by
  by_cases p0 : p = 0
  · have h : out = 1 := forceOne bounded support (by unfold notGain; rw [p0]; linarith)
    simp [decode, p0, h, Gate.acceptsNot]
  · by_cases p1 : p = 1
    · have h : out = 0 := forceZero bounded support (by unfold notGain; rw [p1]; linarith)
      simp [decode, p1, h, Gate.acceptsNot]
    · simp [decode, p0, p1, Gate.acceptsNot]

theorem and_gate {ε p q out : Rat} (threshold : ε < 1 / 3) (pBound : InUnit p)
    (qBound : InUnit q) (bounded : InUnit out)
    (support : WellSupported ε out (andGain p q)) :
    Gate.acceptsAnd (decode p) (decode q) (decode out) = true := by
  by_cases p0 : p = 0
  · have h : out = 0 := forceZero bounded support (by unfold andGain; rw [p0]; linarith [qBound.2])
    simp [decode, p0, h, Gate.acceptsAnd]
  · by_cases q0 : q = 0
    · have h : out = 0 := forceZero bounded support (by unfold andGain; rw [q0]; linarith [pBound.2])
      simp [decode, p0, q0, h, Gate.acceptsAnd]
    · by_cases p1 : p = 1 <;> by_cases q1 : q = 1
      · have h : out = 1 :=
          forceOne bounded support (by unfold andGain; rw [p1, q1]; linarith)
        simp [decode, p1, q1, h, Gate.acceptsAnd]
      · simp [decode, q0, p1, q1, Gate.acceptsAnd]
      · simp [decode, p0, p1, q1, Gate.acceptsAnd]
      · simp [decode, p0, q0, p1, q1, Gate.acceptsAnd]

theorem purify_gate {ε p left right : Rat} (threshold : ε < 1 / 3)
    (leftBound : InUnit left) (rightBound : InUnit right)
    (leftSupport : WellSupported ε left (purifyLeftGain p))
    (rightSupport : WellSupported ε right (purifyRightGain p)) :
    Gate.acceptsPurify (decode p) (decode left) (decode right) = true := by
  have forceLeftOne (h : 1 / 2 ≤ p) : left = 1 :=
    forceOne leftBound leftSupport (by unfold purifyLeftGain; linarith)
  have forceRightZero (h : p ≤ 1 / 2) : right = 0 :=
    forceZero rightBound rightSupport (by unfold purifyRightGain; linarith)
  by_cases p0 : p = 0
  · have hL : left = 0 := forceZero leftBound leftSupport (by unfold purifyLeftGain; rw [p0]; linarith)
    have hR : right = 0 := forceRightZero (by rw [p0]; linarith)
    simp [decode, p0, hL, hR, Gate.acceptsPurify]
  · by_cases p1 : p = 1
    · have hL : left = 1 := forceLeftOne (by rw [p1]; linarith)
      have hR : right = 1 :=
        forceOne rightBound rightSupport (by unfold purifyRightGain; rw [p1]; linarith)
      simp [decode, p1, hL, hR, Gate.acceptsPurify]
    · rcases le_total p (1 / 2) with h | h
      · simp [decode, p0, p1, forceRightZero h, Gate.acceptsPurify]
      · simp [decode, p0, p1, forceLeftOne h, Gate.acceptsPurify]

end TFNP.RestrictedPureCircuitToRestrictedPolymatrixWSNE
