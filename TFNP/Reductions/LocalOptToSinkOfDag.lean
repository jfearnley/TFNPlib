import TFNP.Data.Circuit.Wiring
import TFNP.Problems.LocalOpt
import TFNP.Problems.SinkOfDag

/-!
# LocalOpt to SinkOfDag

A descending LocalOpt move is an increasing-potential edge of the DAG.
A stopped vertex, given either as the distinguished start or by an incoming
edge, is therefore a local optimum.

## References

Göös et al., §2 of
[Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
-/

namespace TFNP.LocalOptToSinkOfDag

open BooleanCircuit
open PTime.Encoding

def build (x : LocalOpt.Instance) : SinkOfDag.Instance :=
  ⟨x.next, x.cost.emitNots x.cost.outputs⟩

def recover (input : LocalOpt.Instance × SinkOfDag.Answer) : LocalOpt.Answer :=
  let (x, answer) := input
  if !x.valid then .invalidInstance
  else match answer with
    | .invalidInstance => .invalidInstance
    | .stoppedStart => .vertex x.next.zero
    | .beforeSink v => .vertex (x.next.eval v)

private theorem build_valid (x : LocalOpt.Instance) (valid : x.valid = true) :
    (build x).valid = true := by
  simp only [LocalOpt.Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
  have ⟨⟨nextValid, costValid⟩, sameWidth⟩ := valid
  have negValid := emitNots_valid x.cost x.cost.outputs costValid (pins_bounded _ costValid)
  change (x.next.validSelfMap && (x.cost.emitNots x.cost.outputs).valid &&
    x.next.inputWidth == x.cost.inputWidth) = true
  simp [nextValid, negValid, sameWidth]

private theorem isEdge (x : LocalOpt.Instance) (valid : x.valid = true) (v : Bits) :
    (build x).hasEdge v = true ↔ LocalOpt.costAt x (x.next.eval v) < LocalOpt.costAt x v := by
  simp only [LocalOpt.Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
  have costValid := valid.1.2
  have evaluation (w : Bits) : (x.cost.emitNots x.cost.outputs).eval w =
      (x.cost.eval w).map Bool.not := emitNots_eval _ _ _ (pins_bounded _ costValid)
  change (decide (LocalOpt.unsigned ((x.cost.emitNots x.cost.outputs).eval v) <
    LocalOpt.unsigned ((x.cost.emitNots x.cost.outputs).eval (x.next.eval v)))) = true ↔ _
  rw [evaluation, evaluation, decide_eq_true_eq]
  have current := LocalOpt.unsigned_complement (x.cost.eval v)
  have successor := LocalOpt.unsigned_complement (x.cost.eval (x.next.eval v))
  rw [x.cost.eval_length] at current successor
  change _ ↔ LocalOpt.unsigned (x.cost.eval (x.next.eval v)) < LocalOpt.unsigned (x.cost.eval v)
  omega

theorem correct (x : LocalOpt.Instance) (answer : SinkOfDag.Answer)
    (solution : SinkOfDag.IsSolution (build x) answer) :
    LocalOpt.IsSolution x (recover (x, answer)) := by
  by_cases valid : x.valid = true
  · have optimal (v : Bits) (width : v.length = x.next.inputWidth)
        (stopped : ¬ (build x).hasEdge v = true) : LocalOpt.IsSolution x (.vertex v) := by
      have improves := not_lt.mp (fun h => stopped ((isEdge x valid v).mpr h))
      simp only [LocalOpt.IsSolution, LocalOpt.check, Bool.and_eq_true, beq_iff_eq,
        decide_eq_true_eq]
      exact ⟨⟨valid, width⟩, improves⟩
    cases answer with
    | invalidInstance =>
      simp [SinkOfDag.IsSolution, SinkOfDag.check, build_valid x valid] at solution
    | stoppedStart =>
      simp only [SinkOfDag.IsSolution, SinkOfDag.check, Bool.and_eq_true, Bool.not_eq_true'] at solution
      simpa [recover, valid] using optimal x.next.zero x.next.zero_length (by
        change ¬ (build x).hasEdge (build x).start = true
        exact fun h => Bool.false_ne_true (solution.2.symm.trans h))
    | beforeSink v =>
      simp only [SinkOfDag.IsSolution, SinkOfDag.check, Bool.and_eq_true, Bool.not_eq_true'] at solution
      have width := (build x).successor_length (build_valid x valid) v
      simpa [recover, valid] using optimal (x.next.eval v) width (by
        change ¬ (build x).hasEdge ((build x).successor.eval v) = true
        exact fun h => Bool.false_ne_true (solution.2.symm.trans h))
  · simp [recover, LocalOpt.IsSolution, LocalOpt.check, valid]

/-! ## Polynomial-time certificates -/

ptime_encoding recoveryEncoding : LocalOpt.Instance × SinkOfDag.Answer

ptime_compile_compact [build, recover]

end TFNP.LocalOptToSinkOfDag

namespace TFNP

open PTime.Encoding LocalOptToSinkOfDag in
def localOptToSinkOfDagReduction : Reduction LocalOpt.problem SinkOfDag.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (LocalOpt.Instance.binaryEncoding.encode x ++
        (SinkOfDag.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
