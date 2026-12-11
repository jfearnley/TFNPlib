import TFNP.Data.Polymatrix.Nash
import TFNP.Problems.PolymatrixWSNE

/-!
# Approximate Nash equilibria in 3-sparse win–lose bimatrix games

An instance stores a two-player game and its rational tolerance, which is
determined by the larger action count. Payoffs are zero or one, with at most
three nonzero entries per row and column of each player's matrix. We use
TFNPlib's normalized presentation, in which a constant payoff matrix is zero.
The column player's matrix is indexed by that player's own action first.

## References

Batziou, Fearnley, Ghosh and Savani, §3 and Corollary 1 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.SparseWinLoseBimatrix

open PTime.Encoding PTime.TM Polymatrix

private def matrixCheck (matrix : PayoffMatrix) (columns : Nat) : Bool :=
  matrix.all (fun row =>
    row.all (fun q => q == Rational.zero || q == Rational.one) &&
      decide ((row.filter fun q => q.numerator != 0).length ≤ 3)) &&
  (List.range columns).all (fun column =>
    decide ((matrix.filter fun row => ((row[column]?).getD Rational.zero).numerator != 0).length ≤ 3))

/-- A game with two players and one interaction containing the two payoff matrices. -/
def isSparseWinLose (g : Game) : Bool :=
  match g.actions, g.edges with
  | [row, column], [edge] =>
      edge.left == 0 && edge.right == 1 &&
      matrixCheck edge.leftPayoff column.length && matrixCheck edge.rightPayoff row.length
  | _, _ => false

structure Data where
  game : Game
  tolerance : Rational
  deriving BinaryEncoding

def Data.actionCount (x : Data) : Nat :=
  max (x.game.actionCount 0) (x.game.actionCount 1)

/-- The tolerance is stored so that the verifier can read it directly. The
instance invariant fixes it to the declared function of the game size. -/
abbrev Instance (accuracy : Nat → Rat) := {x : Data //
  x.game.valid = true ∧ x.game.Normalized ∧ isSparseWinLose x.game = true ∧
  x.tolerance.valid = true ∧ x.tolerance.toRat = accuracy x.actionCount}

abbrev Answer := Profile

@[instance_reducible] def instanceEncoding (accuracy : Nat → Rat) : BinaryEncoding (Instance accuracy) :=
  restrictedEncoding Data.binaryEncoding _

private def answerBound : PolynomialBound := ⟨2 * profileCutoffCoefficient, 42⟩

def witnessLimit (g : Game) : Nat :=
  let n := g.encodedSize + 1
  2 * g.profileCutoff * n * n

theorem witnessLimit_eq (g : Game) :
    witnessLimit g = answerBound.eval g.encodedSize := by
  simp only [witnessLimit, Game.profileCutoff_eq, answerBound, PolynomialBound.eval]
  ring

theorem polymatrix_bound_le_witnessLimit (g : PolymatrixWSNE.Instance) :
    ((PolymatrixWSNE.problem Rational.zero).answerBound).eval
      ((PolymatrixWSNE.problem Rational.zero).encoding.encode g).length ≤ witnessLimit g.val := by
  change (profileCutoffCoefficient + 8) * ((Game.binaryEncoding.encode g.val).length + 1)^42 ≤ _
  rw [← Game.encodedSize_eq, witnessLimit_eq]
  exact Nat.mul_le_mul_right _ (by decide : profileCutoffCoefficient + 8 ≤ 2 * profileCutoffCoefficient)

def check (x : Data) (p : Answer) : Bool :=
  decide (probabilityProfileSize p ≤ witnessLimit x.game) &&
    checkApproximateNash x.tolerance x.game p

def IsSolution {accuracy : Nat → Rat} (x : Instance accuracy) (p : Answer) : Prop :=
  check x.val p = true

private theorem gameSize_le_dataSize (x : Data) :
    x.game.encodedSize ≤ (Data.binaryEncoding.encode x).length := by
  rcases x with ⟨g, ε⟩
  rw [Game.encodedSize_eq]
  change (Game.binaryEncoding.encode g).length ≤
    (constructor 0 (Game.binaryEncoding.encode g ++ (Rational.binaryEncoding.encode ε ++ []))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem answer_length {accuracy : Nat → Rat} (x : Instance accuracy) (p : Answer)
    (accepted : IsSolution x p) :
    (probabilityProfileEncoding.encode p).length ≤
      answerBound.eval ((instanceEncoding accuracy).encode x).length := by
  have bounded : probabilityProfileSize p ≤ witnessLimit x.val.game := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp accepted).1
  rw [← probabilityProfileSize_eq]
  apply bounded.trans
  rw [witnessLimit_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (gameSize_le_dataSize x.val) 1) _)

def problem (accuracy : Nat → Rat) : Problem where
  Instance := Instance accuracy
  Answer := Answer
  encoding := instanceEncoding accuracy
  answerEncoding := probabilityProfileEncoding
  IsSolution := IsSolution
  answerBound := answerBound
  answer_length_le := answer_length

end TFNP.SparseWinLoseBimatrix
