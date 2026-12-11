import TFNP.Core.Branch
import TFNP.Problems.RestrictedPolymatrixWSNE.Graph
import TFNP.Problems.RestrictedPolymatrixWSNE.Profiles
import TFNP.Data.RationalSize
import TFNP.Data.Circuit.Boolean
import TFNP.Problems.PolymatrixWSNE.Budget

/-!
# Additive well-supported equilibria at degree at most three

An instance is a normalized two-action game with valid rational payoffs,
a checked bipartition, and at most three interactions per player. The
proof fields are carried by the Lean instance type. Its encoding contains
the game and coloring.

The verifier takes a fixed rational tolerance and checks a bounded rational
profile. The profile cutoff is polynomial in the encoded instance length.

## References

Deligkas, Fearnley, Hollender and Melissourgos give the normalization and
additive support conditions in §4.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPolymatrixWSNE

open PTime PTime.Encoding PTime.TM Polymatrix

structure GameData where
  game : TwoActionGame
  colors : Bits
  deriving Repr, DecidableEq, BinaryEncoding

abbrev Instance := {x : GameData // x.game.validGraph x.colors = true ∧
  x.game.edges.all Edge₂.validPayoffs = true ∧ x.game.Normalized}
abbrev Answer := List Rational

ptime_encoding matrixProfileEncoding : List Rational
ptime_encoding edgeListEncoding : List Edge₂

private def matrixLength (m : Matrix₂) : Nat :=
  1 + m.zeroZero.encodedLength + m.zeroOne.encodedLength + m.oneZero.encodedLength + m.oneOne.encodedLength

private theorem matrixLength_eq (m : Matrix₂) :
    matrixLength m = (Matrix₂.binaryEncoding.encode m).length := by
  rcases m with ⟨a, b, c, d⟩
  change 1 + a.encodedLength + b.encodedLength + c.encodedLength + d.encodedLength =
    (constructor 0 (Rational.binaryEncoding.encode a ++ (Rational.binaryEncoding.encode b ++
      (Rational.binaryEncoding.encode c ++ (Rational.binaryEncoding.encode d ++ []))))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    Rational.encodedLength_eq]
  omega

private def edgeLength (e : Edge₂) : Nat :=
  3 + 2 * Rational.bitCount e.left + 2 * Rational.bitCount e.right +
    matrixLength e.leftPayoff + matrixLength e.rightPayoff

private theorem edgeLength_eq (e : Edge₂) :
    edgeLength e = (Edge₂.binaryEncoding.encode e).length := by
  rcases e with ⟨l, r, a, b⟩
  change 3 + 2 * Rational.bitCount l + 2 * Rational.bitCount r + matrixLength a + matrixLength b =
    (constructor 0 (encodeNat l ++ (encodeNat r ++ (Matrix₂.binaryEncoding.encode a ++
      (Matrix₂.binaryEncoding.encode b ++ []))))).length
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil,
    Rational.bitCount_eq, encodeNat_length, matrixLength_eq]
  omega

private def edgeListLength (es : List Edge₂) : Nat :=
  es.foldl (fun n edge => n + (3 + edgeLength edge)) 1

private theorem edgeListLength_eq (es : List Edge₂) :
    edgeListLength es = (edgeListEncoding.encode es).length := by
  have size (n : Nat) :
      es.foldl (fun n edge => n + (3 + edgeLength edge)) (n + 1) =
        n + (edgeListEncoding.encode es).length := by
    induction es generalizing n with
    | nil =>
      change n + 1 = n + (constructor 0 []).length
      simp [constructor, encodeNat_zero]
    | cons e es ih =>
      change es.foldl (fun n edge => n + (3 + edgeLength edge)) ((n + 1) + (3 + edgeLength e)) =
        n + (constructor 1
          (Edge₂.binaryEncoding.encode e ++ (edgeListEncoding.encode es ++ []))).length
      rw [show n + 1 + (3 + edgeLength e) = n + (3 + edgeLength e) + 1 by omega, ih]
      simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
        edgeLength_eq]
      omega
  simpa only [Nat.zero_add, edgeListLength] using size 0

private def instanceLength (x : GameData) : Nat :=
  4 + 4 * x.game.players.length + edgeListLength x.game.edges + 4 * x.colors.length

private theorem instanceLength_eq (x : GameData) :
    instanceLength x = (GameData.binaryEncoding.encode x).length := by
  rcases x with ⟨⟨players, edges⟩, colors⟩
  change 4 + 4 * players.length + edgeListLength edges + 4 * colors.length =
    (constructor 0 (constructor 0 (unitPortsEncoding.encode players ++
      (edgeListEncoding.encode edges ++ [])) ++ (vertexEncoding.encode colors ++ []))).length
  have hp : (unitPortsEncoding.encode players).length = 4 * players.length + 1 := by
    rw [BooleanCircuit.unitList_encode, BooleanCircuit.encodeUnitList_length]
  simp only [constructor, encodeNat_zero, List.length_append, List.length_cons, List.length_nil, hp,
    edgeListLength_eq, BooleanCircuit.vertex_size]
  omega

private theorem players_length_le (x : GameData) : x.game.players.length ≤ instanceLength x := by
  unfold instanceLength
  omega

/-- Per-probability cutoff in encoded bits. -/
def profileCutoff (x : GameData) : Nat := x.game.toGame.profileCutoff

private theorem listSize_edges (edges : List Edge₂) :
    listSize (fun e : Edge₂ => (Edge₂.binaryEncoding.encode e).length) edges = edgeListLength edges := by
  have loop (edges : List Edge₂) (start : Nat) :
      edges.foldl (fun n edge => n + (3 + edgeLength edge)) (start + 1) =
        start + listSize (fun e : Edge₂ => (Edge₂.binaryEncoding.encode e).length) edges := by
    induction edges generalizing start with
    | nil => rfl
    | cons edge rest ih =>
      rw [List.foldl_cons, show start + 1 + (3 + edgeLength edge) = start + (3 + edgeLength edge) + 1 by omega,
        ih, listSize, ← edgeLength_eq]
      omega
  simpa only [Nat.zero_add, edgeListLength] using (loop edges 0).symm

/-- Embedding in the general game preserves the probability cutoff. -/
theorem profileCutoff_toGame (x : Instance) : x.val.game.toGame.profileCutoff = profileCutoff x.val := rfl

private def restrictedCutoffCoefficient : Nat := profileCutoffCoefficient * 43^40

private theorem profileCutoff_le (x : GameData) :
    profileCutoff x ≤ restrictedCutoffCoefficient * (instanceLength x + 1)^40 := by
  have edges := length_le_listSize (fun e : Edge₂ => (Edge₂.binaryEncoding.encode e).length) x.game.edges
  rw [listSize_edges] at edges
  have size : x.game.toGame.encodedSize + 1 ≤ 43 * (instanceLength x + 1) := by
    rw [TwoActionGame.toGame_encodedSize, listSize_edges, instanceLength]
    omega
  change x.game.toGame.profileCutoff ≤ restrictedCutoffCoefficient * (instanceLength x + 1)^40
  rw [Game.profileCutoff_eq]
  calc
    _ ≤ profileCutoffCoefficient * (43 * (instanceLength x + 1))^40 :=
      Nat.mul_le_mul_left _ (Nat.pow_le_pow_left size 40)
    _ = restrictedCutoffCoefficient * (instanceLength x + 1)^40 := by
      let n := instanceLength x + 1
      exact (congrArg (profileCutoffCoefficient * ·) (Nat.mul_pow 43 n 40)).trans
        (Nat.mul_assoc profileCutoffCoefficient (43^40) (n^40)).symm

def checkBudget (x : GameData) (answer : Answer) : Bool :=
  let cap := profileCutoff x
  answer.all (fun q => q.encodedLength ≤ cap)

def checkCanonical (ε : Rational) (x : GameData) (answer : Answer) : Bool :=
  checkBudget x answer && checkProfile ε x.game answer

def check (ε : Rational) (x : GameData) (answer : Answer) : Bool :=
  checkCanonical ε.normalize x answer


def IsSolution (ε : Rational) (x : Instance) (answer : Answer) : Prop := check ε x.val answer = true

private theorem listLength_bound (ps : Answer) (limit : Nat)
    (valid : ∀ p ∈ ps, p.encodedLength ≤ limit) :
    (matrixProfileEncoding.encode ps).length ≤ ps.length * (3 + limit) + 1 := by
  induction ps with
  | nil =>
    change (constructor 0 []).length ≤ 0 * (3 + limit) + 1
    simp [constructor, encodeNat_zero]
  | cons p ps ih =>
    have h := valid p (List.mem_cons_self ..)
    have rest := ih (fun q h => valid q (List.mem_cons_of_mem _ h))
    change (constructor 1
      (Rational.binaryEncoding.encode p ++ (matrixProfileEncoding.encode ps ++ []))).length ≤ _
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
      Nat.add_mul, Nat.one_mul, ← Rational.encodedLength_eq]
    omega

@[instance_reducible] def instanceEncoding : BinaryEncoding Instance :=
  restrictedEncoding GameData.binaryEncoding _

/-- The witness budget bounds any profile with one probability per player. -/
theorem profile_length_le (x : GameData) (answer : Answer)
    (width : answer.length = x.game.players.length) (budget : checkBudget x answer = true) :
    (matrixProfileEncoding.encode answer).length ≤
      (PolynomialBound.mk (restrictedCutoffCoefficient + 4) 41).eval (GameData.binaryEncoding.encode x).length := by
  simp only [checkBudget, List.all_eq_true, decide_eq_true_eq] at budget
  let n := instanceLength x + 1
  have npos : 1 ≤ n := by simp [n]
  have n40 := Nat.one_le_pow 40 n npos
  have n41 := Nat.one_le_pow 41 n npos
  have count : answer.length ≤ n := width.trans_le
    ((players_length_le x).trans (Nat.le_succ _))
  have cutoff : profileCutoff x ≤ restrictedCutoffCoefficient * n^40 := profileCutoff_le x
  have limit : 3 + profileCutoff x ≤ (restrictedCutoffCoefficient + 3) * n^40 := by
    rw [Nat.add_mul]
    omega
  have volume := Nat.mul_le_mul count limit
  rw [show n * ((restrictedCutoffCoefficient + 3) * n^40) = (restrictedCutoffCoefficient + 3) * n^41 by ring,
    Nat.add_mul restrictedCutoffCoefficient 3] at volume
  have checked := listLength_bound answer (profileCutoff x) budget
  change (matrixProfileEncoding.encode answer).length ≤
    (restrictedCutoffCoefficient + 4) * ((GameData.binaryEncoding.encode x).length + 1)^41
  rw [← instanceLength_eq]
  change (matrixProfileEncoding.encode answer).length ≤ (restrictedCutoffCoefficient + 4) * n^41
  rw [Nat.add_mul]
  omega

def problem (ε : Rational) : Problem where
  Instance := Instance
  Answer := Answer
  encoding := instanceEncoding
  answerEncoding := matrixProfileEncoding
  IsSolution := IsSolution ε
  answerBound := ⟨restrictedCutoffCoefficient + 4, 41⟩
  answer_length_le x answer solution := by
    have h : (checkBudget x.val answer && checkProfile ε.normalize x.val.game answer) = true := solution
    exact profile_length_le x.val answer
      (checkProfile_sound ε.normalize x.val.game answer (Bool.and_eq_true_iff.mp h).2).1
      (Bool.and_eq_true_iff.mp h).1

end TFNP.RestrictedPolymatrixWSNE
