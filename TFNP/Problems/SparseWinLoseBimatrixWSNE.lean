import TFNP.Problems.SparseWinLoseBimatrix

/-!
# Well-supported equilibrium in 3-sparse win–lose bimatrix games

An instance is the same game and size-indexed rational tolerance as for
approximate Nash equilibrium. Every played action must be within the
tolerance of every pure deviation. The witness budget accommodates the
probabilities produced when reallocating mass from an approximate Nash
equilibrium.

## References

Batziou, Fearnley, Ghosh and Savani, §3 and Theorem 6 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.SparseWinLoseBimatrixWSNE

open PTime.TM Polymatrix BimatrixNash

abbrev Instance := SparseWinLoseBimatrix.Instance
abbrev Answer := Profile

def witnessLimit (g : Game) : Nat :=
  let n := g.encodedSize + 1
  1 + n * (4 + n * (11 + 4 * (BimatrixNash.witnessLimit g * n)))

def check (x : Data) (p : Answer) : Bool :=
  decide (probabilityProfileSize p ≤ witnessLimit x.game) &&
    checkSupportedProfile x.tolerance x.game p

def IsSolution {accuracy : Nat → Rat} (x : Instance accuracy) (p : Answer) : Prop :=
  check x.val p = true

private def answerBound : PolynomialBound := ⟨16 + 8 * profileCutoffCoefficient, 45⟩

private theorem witnessLimit_le (g : Game) : witnessLimit g ≤ answerBound.eval g.encodedSize := by
  unfold witnessLimit answerBound PolynomialBound.eval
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
  IsSolution x p := check x.val p = true
  answerBound := answerBound
  answer_length_le := by
    intro x p accepted
    rw [← probabilityProfileSize_eq]
    have bounded : probabilityProfileSize p ≤ witnessLimit x.val.game := by
      simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp accepted).1
    exact bounded.trans ((witnessLimit_le _).trans
      (answerBound.eval_mono (BimatrixNash.gameSize_le_dataSize x.val)))

def problem (accuracy : Nat → Rat) : Problem :=
  problemFor (SparseWinLoseBimatrix.WellFormed accuracy)

end TFNP.SparseWinLoseBimatrixWSNE
