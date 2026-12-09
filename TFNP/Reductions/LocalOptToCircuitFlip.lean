import TFNP.Data.Circuit.ProgramCircuit
import TFNP.Reductions.LocalOptToCircuitFlip.Descent

/-!
# LocalOpt reduces to CircuitFlip

The constructed circuit uses two copies of a state and a selector bit.
Either a flip makes the inactive copy agree with one more successor bit,
or the two copies are consistent and the selector can take a descending move.

## References

Johnson, Papadimitriou and Yannakakis, Theorem 1 of
[How Easy Is Local Search?](https://doi.org/10.1016/0022-0000(88)90046-3),
prove hardness by simulating improving moves with single-bit flips.
The construction here uses one active copy at a time and extracts an answer
from any local optimum.
-/

namespace TFNP.LocalOptToCircuitFlip

open PTime PTime.Encoding PTime.TM ProgramCircuit

ptime_encoding programInputEncoding : LocalOpt.Instance × Bits

private noncomputable def programCertificate :
    @Certificate (LocalOpt.Instance × Bits) (fun _ => Bits) programInputEncoding (fun _ => Raw.encoding) program :=
  (Raw.deserializeBoolList vertexEncoding BooleanCircuit.vertex_encode).comp program_tm_certificate

private def ports (x : LocalOpt.Instance) : Ports :=
  pairPorts (LocalOpt.Instance.binaryEncoding.encode x, inputAxes x, outputAxes x)

noncomputable def buildInstance (x : LocalOpt.Instance) : CircuitFlip.Instance :=
  specialize programCertificate (ports x)

theorem buildInstance_correct (x : LocalOpt.Instance) (v : Bits) (w : v.length = (inputAxes x).length) :
    (buildInstance x).valid = true ∧ (buildInstance x).inputWidth = (inputAxes x).length ∧
      (buildInstance x).outputWidth = (outputAxes x).length ∧ (buildInstance x).eval v = program (x, v) := by
  have encode : programInputEncoding.encode (x, v) = (ports x).header ++ encodeList encodeBool v := by
    change constructor 0 (LocalOpt.Instance.binaryEncoding.encode x ++ (vertexEncoding.encode v ++ [])) = _
    simp only [ports, pairPorts, constructor, encodeNat_zero, BooleanCircuit.vertex_encode,
      List.append_nil, List.cons_append, List.nil_append]
  exact specialize_correct programCertificate (ports x) x v w (program_length x v w) encode

def recover (input : LocalOpt.Instance × CircuitFlip.Answer) : LocalOpt.Answer :=
  let (x, answer) := input
  if x.valid then
    match answer with
    | .invalidInstance => .invalidInstance
    | .assignment v => .vertex (active (x, v))
  else .invalidInstance

theorem correct (x : LocalOpt.Instance) (a : CircuitFlip.Answer)
    (accepted : CircuitFlip.IsSolution (buildInstance x) a) : LocalOpt.IsSolution x (recover (x, a)) := by
  cases valid : x.valid with
  | false => simp [recover, LocalOpt.IsSolution, LocalOpt.check, valid]
  | true =>
    let seed := (inputAxes x).map fun _ => false
    have seedWidth : seed.length = (inputAxes x).length := List.length_map _
    obtain ⟨syntaxOK, inputWidth, _, _⟩ := buildInstance_correct x seed seedWidth
    cases a with
    | invalidInstance => simp [CircuitFlip.IsSolution, CircuitFlip.check, syntaxOK] at accepted
    | assignment v =>
      obtain ⟨_, w, h⟩ := CircuitFlip.isSolution_assignment.mp accepted
      have width := w.trans inputWidth
      have eval := (buildInstance_correct x v width).2.2.2
      have optimal : ∀ u ∈ CircuitFlip.neighbors v,
          LocalOpt.unsigned (program (x, v)) ≤ LocalOpt.unsigned (program (x, u)) := by
        intro u neighbor
        have uWidth := (CircuitFlip.mem_neighbors_length neighbor).trans width
        have uEval := (buildInstance_correct x u uWidth).2.2.2
        simpa only [CircuitFlip.cost, eval, uEval] using h u neighbor
      simpa only [recover, valid, ↓reduceIte] using active_optimal x valid v width optimal

ptime_compile_compact recover
ptime_encoding recoveryEncoding : LocalOpt.Instance × CircuitFlip.Answer

private noncomputable def instanceCertificate :
    @Certificate LocalOpt.Instance (fun _ => CircuitFlip.Instance) LocalOpt.Instance.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) buildInstance :=
  (specializeCertificate programCertificate).comp
    (pairPortsCertificate LocalOpt.Instance.binaryEncoding inputAxes outputAxes
      inputAxes_tm_certificate outputAxes_tm_certificate)

end TFNP.LocalOptToCircuitFlip

namespace TFNP

open PTime.Encoding LocalOptToCircuitFlip

noncomputable def localOptToCircuitFlipReduction : Reduction LocalOpt.problem CircuitFlip.problem :=
  Reduction.ofCompiled buildInstance recover ⟨instanceCertificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (LocalOpt.Instance.binaryEncoding.encode x ++
        (CircuitFlip.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]; rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
