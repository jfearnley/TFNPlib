import TFNP.Data.ListEncodingSize
import TFNP.Data.RationalSize
import TFNP.Data.RationalArithmetic

/-!
# Approximate Consensus Halving

Each agent has a normalized nonnegative piecewise-constant density on
`[0, 1]`, represented by rational blocks. Overlapping blocks add their
densities. An answer gives at most as many ordered rational cuts as there
are agents. The signs alternate from the first interval. Each agent's
absolute value difference between the two signs must be at most ε.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Definition 1 and Theorem 1.1 of
[Constant Inapproximability for PPA](https://arxiv.org/pdf/2201.10011).
-/

namespace TFNP.ConsensusHalving

open PTime PTime.Encoding

structure Block where
  left : Rational
  right : Rational
  density : Rational
  deriving Repr, DecidableEq, BinaryEncoding

abbrev Agent := List Block

structure Instance where
  agents : List Agent
  epsilon : Rational
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | cuts (points : List Rational)
  deriving Repr, DecidableEq, BinaryEncoding

def inInterval (p : Rational) : Bool :=
  p.denominator > 0 && 0 ≤ p.numerator && p.le Rational.one

def Block.valid (b : Block) : Bool :=
  inInterval b.left && inInterval b.right && b.left.le b.right &&
    b.density.denominator > 0 && 0 ≤ b.density.numerator

def Block.valueOn (b : Block) (left right : Rational) : Rational :=
  let lo := if left.le b.left then b.left else left
  let hi := if b.right.le right then b.right else right
  if lo.le hi then (hi.subRaw lo).mulRaw b.density else Rational.zero

def valueOn (agent : Agent) (left right : Rational) : Rational :=
  agent.foldl (fun total b => total.addRaw (b.valueOn left right)) Rational.zero

def agentValid (agent : Agent) : Bool :=
  agent.all Block.valid &&
    let total := valueOn agent Rational.zero Rational.one
    total.numerator == Int.ofNat total.denominator

def Instance.valid (x : Instance) : Bool :=
  x.epsilon.denominator > 0 && x.epsilon.numerator > 0 && x.agents.all agentValid

def orderedCuts : Rational → List Rational → Bool
  | left, [] => left.le Rational.one
  | left, point :: rest => inInterval point && left.le point && orderedCuts point rest

def difference (agent : Agent) (points : List Rational) : Rational :=
  let result := (points ++ [Rational.one]).foldl (fun (state : Rational × Bool × Rational) right =>
    let value := valueOn agent state.1 right
    (right, !state.2.1, state.2.2.addRaw (if state.2.1 then value else value.negate)))
    (Rational.zero, true, Rational.zero)
  result.2.2

def balanced (epsilon : Rational) (points : List Rational) (agent : Agent) : Bool :=
  let d := difference agent points
  (⟨Int.ofNat d.numerator.natAbs, d.denominator⟩ : Rational).le epsilon

def Block.encodedLength (b : Block) : Nat :=
  1 + b.left.encodedLength + b.right.encodedLength + b.density.encodedLength

theorem Block.encodedLength_eq (b : Block) : b.encodedLength = (Block.binaryEncoding.encode b).length := by
  rcases b with ⟨left, right, density⟩
  change _ = (constructor 0 (Rational.binaryEncoding.encode left ++
    (Rational.binaryEncoding.encode right ++ (Rational.binaryEncoding.encode density ++ [])))).length
  simp only [Block.encodedLength, Rational.encodedLength_eq, constructor, encodeNat_zero,
    List.length_cons, List.length_append, List.length_nil]
  omega

def agentSize (agent : Agent) : Nat := listEncodingSize Block.encodedLength agent

def Instance.size (x : Instance) : Nat := 1 + listEncodingSize agentSize x.agents + x.epsilon.encodedLength

ptime_encoding agentEncoding : Agent
ptime_encoding agentsEncoding : List Agent
ptime_encoding pointsEncoding : List Rational

theorem Instance.size_eq (x : Instance) : x.size = (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨agents, epsilon⟩
  have agentEq (a : Agent) : agentSize a = (agentEncoding.encode a).length :=
    listEncodingSize_eq Block.encodedLength Block.binaryEncoding.encode agentEncoding.encode
      Block.encodedLength_eq rfl (fun _ _ => rfl) a
  have agentsEq : listEncodingSize agentSize agents = (agentsEncoding.encode agents).length :=
    listEncodingSize_eq agentSize agentEncoding.encode agentsEncoding.encode agentEq rfl (fun _ _ => rfl) agents
  change 1 + listEncodingSize agentSize agents + epsilon.encodedLength =
    (constructor 0 (agentsEncoding.encode agents ++ (Rational.binaryEncoding.encode epsilon ++ []))).length
  simp only [agentsEq, Rational.encodedLength_eq, constructor, encodeNat_zero, List.length_cons,
    List.length_append, List.length_nil]
  omega

def Answer.encodedLength : Answer → Nat
  | .invalidInstance => 1
  | .cuts points => 3 + listEncodingSize Rational.encodedLength points

theorem Answer.encodedLength_eq (a : Answer) : a.encodedLength = (Answer.binaryEncoding.encode a).length := by
  cases a with
  | invalidInstance =>
    change 1 = (constructor 0 []).length
    simp [constructor, encodeNat_zero]
  | cuts points =>
    have pointsEq : listEncodingSize Rational.encodedLength points = (pointsEncoding.encode points).length :=
      listEncodingSize_eq Rational.encodedLength Rational.binaryEncoding.encode pointsEncoding.encode
        Rational.encodedLength_eq rfl (fun _ _ => rfl) points
    change 3 + listEncodingSize Rational.encodedLength points =
      (constructor 1 (pointsEncoding.encode points ++ [])).length
    simp only [pointsEq, constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
    omega

def Instance.cutoff (x : Instance) : Nat :=
  let n := x.size + 1
  128 * (n * n) * (n * n)

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .cuts points) =>
      x.valid && (Answer.cuts points).encodedLength ≤ x.cutoff &&
        points.length ≤ x.agents.length && orderedCuts Rational.zero points &&
        x.agents.all (balanced x.epsilon points)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 128 4).eval (Instance.binaryEncoding.encode x).length := by
  have bound : x.cutoff = (TM.PolynomialBound.mk 128 4).eval (Instance.binaryEncoding.encode x).length := by
    unfold Instance.cutoff TM.PolynomialBound.eval
    rw [x.size_eq]
    ring
  rw [← bound, ← a.encodedLength_eq]
  cases a with
  | invalidInstance =>
    change 1 ≤ 128 * ((x.size + 1) * (x.size + 1)) * ((x.size + 1) * (x.size + 1))
    exact Nat.succ_le_of_lt (by positivity)
  | cuts points =>
    simp only [IsSolution, check, Bool.and_eq_true, decide_eq_true_eq] at h
    exact h.1.1.1.2

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨128, 4⟩
  answer_length_le := answer_length

end TFNP.ConsensusHalving
