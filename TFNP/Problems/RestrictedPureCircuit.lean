import TFNP.Problems.PureCircuit

/-!
# RestrictedPureCircuit

Use NOT, robust AND, and PURIFY. Each node is the input of one gate, and
the interaction graph has maximum degree three. An explicit two-coloring
certifies bipartiteness and is checked against each interaction.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Corollary 2.3 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.RestrictedPureCircuit

open PTime PTime.Encoding

structure Instance where
  circuit : PureCircuit.Instance
  colors : Bits
  deriving Repr, DecidableEq, BinaryEncoding

abbrev Answer := PureCircuit.Answer

ptime_encoding checkInputEncoding : Instance × Answer

def permitted : PureCircuit.Gate → Bool
  | .nor .. => false
  | .not .. | .and .. | .purify .. => true

def color (colors : Bits) (i : Nat) : Bool := colors[i]?.getD false

def crosses (colors : Bits) (gate : PureCircuit.Gate) : Bool :=
  gate.inputs.all fun src =>
    gate.outputs.all fun dst => !(color colors src == color colors dst)

def degreeContribution (vertex : Nat) (gate : PureCircuit.Gate) : Nat :=
  (if gate.inputs.contains vertex then gate.outputs.length else 0) +
  (if gate.outputs.contains vertex then gate.inputs.length else 0)

def vertexDegree (gates : List PureCircuit.Gate) (vertex : Nat) : Nat :=
  gates.foldl (fun degree gate => degree + degreeContribution vertex gate) 0

def Instance.valid (x : Instance) : Bool :=
  let n := x.circuit.nodes.length
  let inputs := x.circuit.gates.flatMap PureCircuit.Gate.inputs
  x.circuit.valid && x.colors.length == n && x.circuit.gates.all permitted &&
    x.circuit.gates.all (crosses x.colors) &&
    inputs.length == n && inputs.dedup.length == n &&
    (List.range n).all (fun vertex => vertexDegree x.circuit.gates vertex ≤ 3)

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .assignment values) =>
    x.valid && values.length == x.circuit.nodes.length &&
      x.circuit.gates.all (PureCircuit.Gate.accepts values)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

private theorem nodes_size (x : Instance) :
    4 * x.circuit.nodes.length + 1 ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨circuit, colors⟩
  have size := PureCircuit.nodes_size circuit
  change 4 * circuit.nodes.length + 1 ≤ (constructor 0
    (PureCircuit.Instance.binaryEncoding.encode circuit ++ (vertexEncoding.encode colors ++ []))).length
  simp only [constructor, List.length_append]
  omega

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (PureCircuit.Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 2 1).eval (Instance.binaryEncoding.encode x).length := by
  have size := nodes_size x
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | assignment values =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have length := h.1.2
    have bound := PureCircuit.assignment_size values
    change (constructor 1 (PureCircuit.assignmentEncoding.encode values ++ [])).length ≤ _
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil,
      TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := PureCircuit.Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨2, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0
      (Instance.binaryEncoding.encode x ++ (PureCircuit.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

end TFNP.RestrictedPureCircuit

namespace TFNP

def restrictedPureCircuit : FNPProblem :=
  ⟨RestrictedPureCircuit.problem, ⟨RestrictedPureCircuit.verifier⟩⟩

end TFNP
