import TFNP.Reductions.SinkOfDagToLocalOpt.Circuit

/-!
# SinkOfDag to LocalOpt

Give vertices without an outgoing edge higher cost than every vertex with
one. Reset from those high-cost vertices to the distinguished start. When the
start can move, a local optimum is a vertex whose successor is stopped.
When the start is already stopped, recovery returns that distinguished answer.

## References

Göös et al. describe Sink-of-DAG, its PLS membership, and its relation to
the grid form in [Further Collapses in TFNP](https://arxiv.org/pdf/2202.07761).
-/

namespace TFNP.SinkOfDagToLocalOpt

open PTime.Encoding

ptime_encoding recoveryEncoding : SinkOfDag.Instance × LocalOpt.Answer

ptime_compile build as build
ptime_compile recover as recover

theorem correct (x : SinkOfDag.Instance) (a : LocalOpt.Answer) :
    LocalOpt.IsSolution (build x) a → SinkOfDag.IsSolution x (recover (x, a)) :=
  correct_of_layout x (build x) (build_layout x) a

end TFNP.SinkOfDagToLocalOpt

namespace TFNP

open PTime.Encoding SinkOfDagToLocalOpt in
def sinkOfDagToLocalOptReduction : Reduction SinkOfDag.problem LocalOpt.problem :=
  Reduction.ofCompiled build recover ⟨build_tm_certificate⟩
    (PairInput.ofCanonical recoveryEncoding (by
      intro x a
      change constructor 0 (SinkOfDag.Instance.binaryEncoding.encode x ++
        (LocalOpt.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
