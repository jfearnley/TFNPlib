import TFNP.Core.Branch
import TFNP.Data.Polymatrix.Nash
import TFNP.Problems.PolymatrixWSNE.Budget

/-!
# Approximate Nash equilibrium in a rational bimatrix game

Each player has a nonempty list of actions and an arbitrary rational payoff
matrix. In each player's matrix, their own action indexes the row and the
opponent's action indexes the column. The instance includes the additive
tolerance, which is fixed by the larger action count. An answer is a
rational mixed profile whose encoding fits the witness budget and for
which no unilateral deviation gains more than the given tolerance.

## References

Batziou, Fearnley, Ghosh and Savani, §3 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.BimatrixNash

open PTime.Encoding PTime.TM Polymatrix

/-- The two-player, single-interaction shape of a bimatrix game. -/
def IsBimatrix (g : Game) : Prop :=
  g.actions.length = 2 ∧ ∃ e, g.edges = [e] ∧ e.left = 0 ∧ e.right = 1

structure Data where
  game : Game
  tolerance : Rational
  deriving BinaryEncoding

def Data.actionCount (x : Data) : Nat :=
  max (x.game.actionCount 0) (x.game.actionCount 1)

/-- Two nonempty action sets, one payoff matrix for each player, and
a rational tolerance determined by the larger action count. -/
def WellFormed (accuracy : Nat → Rat) (x : Data) : Prop :=
  x.game.valid = true ∧ IsBimatrix x.game ∧
    x.tolerance.valid = true ∧ x.tolerance.toRat = accuracy x.actionCount

abbrev Instance (accuracy : Nat → Rat) := {x : Data // WellFormed accuracy x}
abbrev Answer := Profile

@[instance_reducible] def instanceEncoding (admissible : Data → Prop) :
    BinaryEncoding {x : Data // admissible x} :=
  restrictedEncoding Data.binaryEncoding admissible

private def answerBound : PolynomialBound := ⟨2 * profileCutoffCoefficient, 42⟩

def witnessLimit (g : Game) : Nat :=
  let n := g.encodedSize + 1
  2 * g.profileCutoff * n * n

theorem witnessLimit_eq (g : Game) :
    witnessLimit g = answerBound.eval g.encodedSize := by
  simp only [witnessLimit, Game.profileCutoff_eq, answerBound, PolynomialBound.eval]
  ring

def check (x : Data) (p : Answer) : Bool :=
  decide (probabilityProfileSize p ≤ witnessLimit x.game) &&
    checkApproximateNash x.tolerance x.game p

def IsSolution {admissible : Data → Prop} (x : {x : Data // admissible x})
    (p : Answer) : Prop :=
  check x.val p = true

/-- The game encoding is a field of the instance encoding. -/
theorem gameSize_le_dataSize (x : Data) :
    x.game.encodedSize ≤ (Data.binaryEncoding.encode x).length := by
  rcases x with ⟨g, ε⟩
  rw [Game.encodedSize_eq]
  change (Game.binaryEncoding.encode g).length ≤
    (constructor 0 (Game.binaryEncoding.encode g ++ (Rational.binaryEncoding.encode ε ++ []))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil]
  omega

private theorem answer_length {admissible : Data → Prop} (x : {x : Data // admissible x})
    (p : Answer)
    (accepted : IsSolution x p) :
    (probabilityProfileEncoding.encode p).length ≤
      answerBound.eval ((instanceEncoding admissible).encode x).length := by
  have bounded : probabilityProfileSize p ≤ witnessLimit x.val.game := by
    simpa only [decide_eq_true_eq] using (Bool.and_eq_true_iff.mp accepted).1
  rw [← probabilityProfileSize_eq]
  apply bounded.trans
  rw [witnessLimit_eq]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left
    (Nat.add_le_add_right (gameSize_le_dataSize x.val) 1) _)

/-- Refine the admissible instances while keeping the answer relation and encoding. -/
def problemFor (admissible : Data → Prop) : Problem where
  Instance := {x : Data // admissible x}
  Answer := Answer
  encoding := instanceEncoding admissible
  answerEncoding := probabilityProfileEncoding
  IsSolution := IsSolution
  answerBound := answerBound
  answer_length_le := answer_length

def problem (accuracy : Nat → Rat) : Problem :=
  problemFor (WellFormed accuracy)

end TFNP.BimatrixNash
