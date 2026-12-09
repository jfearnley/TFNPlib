import TFNP.Data.Circuit.Unsigned

/-!
# SinkOfDag

Only strictly potential-increasing successor pointers are edges. Find either
a stopped distinguished start or a predecessor of a sink. Reporting the
predecessor gives an efficiently checkable witness that the sink is incident
to an edge.

## References

This is the circuit-and-potential form of Sink-of-DAG described in §1 and
Remark 1 of Göös et al.,
[Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
The distinguished start is the all-zero vertex. The next pointer is a
fixed-width circuit, and the edge test enforces acyclicity by construction.
-/

namespace TFNP.SinkOfDag

open PTime PTime.Encoding
open LocalOpt (unsigned)

structure Instance where
  successor : BooleanCircuit
  potential : BooleanCircuit
  deriving Repr, DecidableEq, BinaryEncoding

inductive Answer where
  | invalidInstance
  | stoppedStart
  | beforeSink (v : Bits)
  deriving Repr, DecidableEq, BinaryEncoding

ptime_encoding checkInputEncoding : Instance × Answer

def Instance.valid (x : Instance) : Bool :=
  x.successor.validSelfMap && x.potential.valid &&
    x.successor.inputWidth == x.potential.inputWidth

def Instance.start (x : Instance) : Bits := x.successor.zero

def Instance.value (x : Instance) (v : Bits) : Nat := unsigned (x.potential.eval v)

def Instance.hasEdge (x : Instance) (v : Bits) : Bool :=
  x.value v < x.value (x.successor.eval v)

def check : Instance × Answer → Bool
  | (x, .invalidInstance) => !x.valid
  | (x, .stoppedStart) => x.valid && !x.hasEdge x.start
  | (x, .beforeSink v) =>
      x.valid && v.length == x.successor.inputWidth && x.hasEdge v &&
        !x.hasEdge (x.successor.eval v)

def IsSolution (x : Instance) (a : Answer) : Prop := check (x, a) = true

theorem Instance.width_le_size (x : Instance) :
    x.successor.inputWidth ≤ (Instance.binaryEncoding.encode x).length := by
  rcases x with ⟨successor, potential⟩
  have bounds := successor.inputWidth_le_size
  change successor.inputWidth ≤ (constructor 0
    (BooleanCircuit.binaryEncoding.encode successor ++
      (BooleanCircuit.binaryEncoding.encode potential ++ []))).length
  simp only [constructor, List.length_append]
  omega

theorem Instance.successor_length (x : Instance) (valid : x.valid = true) (v : Bits) :
    (x.successor.eval v).length = x.successor.inputWidth := by
  simp only [Instance.valid, BooleanCircuit.validSelfMap, Bool.and_eq_true, beq_iff_eq] at valid
  exact (x.successor.eval_length v).trans valid.1.1.2.symm

private theorem answer_length (x : Instance) (a : Answer) (h : IsSolution x a) :
    (Answer.binaryEncoding.encode a).length ≤
      (TM.PolynomialBound.mk 6 1).eval (Instance.binaryEncoding.encode x).length := by
  have size := x.width_le_size
  cases a with
  | invalidInstance =>
    change (constructor 0 []).length ≤ _
    simp only [constructor, encodeNat_zero, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | stoppedStart =>
    change (constructor 1 []).length ≤ _
    simp only [constructor, encodeNat_one, List.cons_append, List.nil_append, List.length_cons,
      List.length_nil, TM.PolynomialBound.eval, pow_one]
    omega
  | beforeSink v =>
    simp only [IsSolution, check, Bool.and_eq_true, beq_iff_eq] at h
    have width := h.1.1.2
    change (constructor 2 (vertexEncoding.encode v ++ [])).length ≤ _
    simp only [constructor, List.append_nil, List.length_append, encodeNat_two, List.length_cons,
      List.length_nil, BooleanCircuit.vertex_size, TM.PolynomialBound.eval, pow_one]
    omega

def problem : Problem where
  Instance := Instance
  Answer := Answer
  encoding := Instance.binaryEncoding
  answerEncoding := Answer.binaryEncoding
  IsSolution := IsSolution
  answerBound := ⟨6, 1⟩
  answer_length_le := answer_length

/-! ## Solution verifier -/

ptime_compile check

def verifier : Verifier problem where
  check := check
  input := PairInput.ofCanonical checkInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
    rfl)
  certified := ⟨check_tm_certificate⟩
  correct _ _ := Iff.rfl

/-! ## Totality -/

private theorem stoppedFrom (x : Instance) (v : Bits) (width : v.length = x.successor.inputWidth)
    (valid : x.valid = true) (active : x.hasEdge v = true) :
    ∃ u, IsSolution x (.beforeSink u) := by
  let u := x.successor.eval v
  have grows : x.value v < x.value u := by
    simpa only [Instance.hasEdge, decide_eq_true_eq] using active
  by_cases advances : x.hasEdge u = true
  · exact stoppedFrom x u (x.successor_length valid v) valid advances
  · refine ⟨v, ?_⟩
    have stopped : x.hasEdge (x.successor.eval v) ≠ true := advances
    simp [IsSolution, check, valid, width, active, stopped]
termination_by 2 ^ x.potential.outputWidth - x.value v
decreasing_by
  have bound := LocalOpt.unsigned_lt_pow (x.potential.eval u)
  rw [x.potential.eval_length] at bound
  change 2 ^ x.potential.outputWidth - x.value u < 2 ^ x.potential.outputWidth - x.value v
  change x.value u < _ at bound
  omega

theorem total : Total problem := by
  intro x
  by_cases valid : x.valid = true
  · by_cases active : x.hasEdge x.start = true
    · obtain ⟨v, h⟩ := stoppedFrom x x.start x.successor.zero_length valid active
      exact ⟨.beforeSink v, h⟩
    · refine ⟨.stoppedStart, ?_⟩
      change IsSolution x .stoppedStart
      simp [IsSolution, check, valid, active]
  · refine ⟨.invalidInstance, ?_⟩
    change IsSolution x .invalidInstance
    simp [IsSolution, check, valid]

end TFNP.SinkOfDag

namespace TFNP

def sinkOfDag : TFNPProblem := ⟨⟨SinkOfDag.problem, ⟨SinkOfDag.verifier⟩⟩, SinkOfDag.total⟩

end TFNP
