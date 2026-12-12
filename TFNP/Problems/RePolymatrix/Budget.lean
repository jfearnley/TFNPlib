import TFNP.Problems.RestrictedPolymatrixWSNE

/-!
# Witness budget for restricted polymatrix equilibria

Section 5 recovers an exact rational conditional probability from each
pair of coordinates in a bimatrix profile. The target game has quadratic
encoded size in the number of original players, and its witness budget
has degree 45. Conditioning grows the bit length by at most a constant
factor. The cutoff below accommodates these recovered coordinates.
-/

namespace TFNP.RePolymatrix

open PTime.Encoding PTime.TM Polymatrix
open RestrictedPolymatrixWSNE (GameData matrixProfileEncoding)

/-- A fixed factor that dominates the target's quadratic encoding constant
raised to its witness degree, with room for the conditioning arithmetic. -/
def coordinateBoundCoefficient : Nat := (2^128)^4

def coordinateBound (players : Nat) : Nat :=
  let n := players + 1
  let n2 := n * n
  let n4 := n2 * n2
  let n8 := n4 * n4
  let n16 := n8 * n8
  let n32 := n16 * n16
  let n64 := n32 * n32
  coordinateBoundCoefficient * (n64 * n16 * n8 * n2)

theorem coordinateBound_eq (players : Nat) :
    coordinateBound players = coordinateBoundCoefficient * (players + 1)^90 := by
  unfold coordinateBound
  ring

def checkBudget (x : GameData) (answer : List Rational) : Bool :=
  let cap := coordinateBound x.game.players.length
  answer.all (fun q => q.encodedLength ≤ cap)

def answerBound : PolynomialBound := ⟨coordinateBoundCoefficient + 4, 91⟩

private theorem players_le_encoding (x : GameData) :
    x.game.players.length ≤ (GameData.binaryEncoding.encode x).length := by
  rcases x with ⟨⟨players, edges⟩, colors⟩
  change players.length ≤ (constructor 0
    (constructor 0 (unitPortsEncoding.encode players ++ _) ++ _)).length
  have hp : (unitPortsEncoding.encode players).length = 4 * players.length + 1 := by
    rw [BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length]
  simp only [constructor, List.length_append, hp]
  omega

theorem profile_length_le (x : GameData) (answer : List Rational)
    (width : answer.length = x.game.players.length) (budget : checkBudget x answer = true) :
    (matrixProfileEncoding.encode answer).length ≤ answerBound.eval (GameData.binaryEncoding.encode x).length := by
  have each : ∀ q ∈ answer, q.encodedLength ≤ coordinateBound x.game.players.length := by
    simpa only [checkBudget, List.all_eq_true, decide_eq_true_eq] using budget
  have len := listSize_le Rational.encodedLength answer (coordinateBound x.game.players.length) each
  let n := (GameData.binaryEncoding.encode x).length + 1
  have players : x.game.players.length + 1 ≤ n := Nat.succ_le_succ (players_le_encoding x)
  have one : 1 ≤ n := by omega
  have n90 := Nat.one_le_pow 90 n one
  have n91 := Nat.one_le_pow 91 n one
  have cap : coordinateBound x.game.players.length ≤ coordinateBoundCoefficient * n^90 := by
    rw [coordinateBound_eq]
    exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left players 90)
  have limit : 3 + coordinateBound x.game.players.length ≤ (coordinateBoundCoefficient + 3) * n^90 := by
    rw [Nat.add_mul]
    omega
  have count : answer.length ≤ n := by rw [width]; omega
  have volume := Nat.mul_le_mul count limit
  rw [show n * ((coordinateBoundCoefficient + 3) * n^90) = (coordinateBoundCoefficient + 3) * n^91 by ring] at volume
  change (probabilityRowEncoding.encode answer).length ≤ (coordinateBoundCoefficient + 4) * n^91
  rw [← probabilityRowSize_eq]
  change listSize Rational.encodedLength answer ≤ _
  rw [Nat.add_mul coordinateBoundCoefficient 4, Nat.add_mul coordinateBoundCoefficient 3] at *
  omega

end TFNP.RePolymatrix
