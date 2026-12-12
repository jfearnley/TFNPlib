import TFNP.Problems.BimatrixNash

/-!
# Well-supported equilibrium in a rational bimatrix game

Every played action must be within the tolerance of every pure deviation.
The standard problem has payoffs in the unit interval. Other game
restrictions can reuse the same answer relation and encoding.

## References

Batziou, Fearnley, Ghosh and Savani, §3 and Theorem 6 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.BimatrixWSNE

open PTime.TM Polymatrix BimatrixNash

/-- All in-bounds payoff entries lie in the unit interval. -/
def UnitPayoffs (g : Game) : Prop :=
  ∀ e ∈ g.edges,
    (∀ a < g.actionCount e.left, ∀ b < g.actionCount e.right, InUnit (e.leftPayoff.entry a b).toRat) ∧
    (∀ a < g.actionCount e.right, ∀ b < g.actionCount e.left, InUnit (e.rightPayoff.entry a b).toRat)

def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  BimatrixNash.WellFormed accuracy x ∧ UnitPayoffs x.game

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := Profile

def witnessLimit (g : Game) : Nat :=
  let n := g.encodedSize + 1
  1 + n * (4 + n * (11 + 4 * (BimatrixNash.witnessLimit g * n)))

def check (x : Data) (p : Answer) : Bool :=
  decide (probabilityProfileSize p ≤ witnessLimit x.game) &&
    checkSupportedProfile x.tolerance x.game p

def IsSolution {admissible : Data → Prop} (x : {x : Data // admissible x}) (p : Answer) : Prop :=
  check x.val p = true

private def answerBound : PolynomialBound := ⟨16 + 8 * profileCutoffCoefficient, 45⟩

theorem witnessLimit_le (g : Game) :
    witnessLimit g ≤ (16 + 8 * profileCutoffCoefficient) * (g.encodedSize + 1)^45 := by
  unfold witnessLimit
  rw [BimatrixNash.witnessLimit_eq]
  let n := g.encodedSize + 1
  change 1 + n * (4 + n * (11 + 4 * ((2 * profileCutoffCoefficient * n^42) * n))) ≤
    (16 + 8 * profileCutoffCoefficient) * n^45
  have one : 1 ≤ n := Nat.succ_le_succ (Nat.zero_le _)
  have square : n^2 ≤ n^45 := Nat.pow_le_pow_right one (by decide)
  have linear : n ≤ n^45 := by simpa only [pow_one] using Nat.pow_le_pow_right one (show 1 ≤ 45 by decide)
  calc
    _ = 1 + 4 * n + 11 * n^2 + (8 * profileCutoffCoefficient) * n^45 := by ring
    _ ≤ n^45 + 4 * n^45 + 11 * n^45 + (8 * profileCutoffCoefficient) * n^45 :=
      Nat.add_le_add_right (Nat.add_le_add
        (Nat.add_le_add (Nat.one_le_pow _ _ one) (Nat.mul_le_mul_left _ linear))
        (Nat.mul_le_mul_left _ square)) _
    _ = _ := by ring

/-- Use the same well-supported answer relation with a different game invariant. -/
def problemFor (admissible : Data → Prop) : Problem where
  Instance := {x : Data // admissible x}
  encoding := BimatrixNash.instanceEncoding admissible
  Answer := Answer
  answerEncoding := probabilityProfileEncoding
  IsSolution := IsSolution
  answerBound := answerBound
  answer_length_le := by
    intro x p accepted
    rw [← probabilityProfileSize_eq]
    have bounded : probabilityProfileSize p ≤ witnessLimit x.val.game := by
      simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp accepted).1
    exact bounded.trans ((witnessLimit_le _).trans
      (answerBound.eval_mono (BimatrixNash.gameSize_le_dataSize x.val)))

def problem (accuracy : Nat → Rat) : Problem :=
  problemFor (WellFormed accuracy)

end TFNP.BimatrixWSNE
