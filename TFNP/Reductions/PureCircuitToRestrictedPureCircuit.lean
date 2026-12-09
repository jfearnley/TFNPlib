import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.EliminateNor
import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.Fanout
import TFNP.Reductions.PureCircuitToRestrictedPureCircuit.Subdivide

/-!
# PureCircuit to RestrictedPureCircuit

Eliminate NOR, assign a distinct purification leaf to each input occurrence,
subdivide to obtain a bipartite graph of degree at most three, and close the
unused inputs. Every step keeps the original wire indices. Recovery checks
whether the source instance is well formed and takes the original prefix.

## References

Deligkas, Fearnley, Hollender and Melissourgos, Corollaries 2.2 and 2.3 and
Appendix A.2 of [Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuitToRestrictedPureCircuit

open PureCircuit PTime.Encoding
open RestrictedPureCircuit (closeUnusedInputs subdivide subdivide_close_valid subdivide_close_recovers
  restrictClosedAssignment subdivideAssignment)

def build (x : PureCircuit.Instance) : RestrictedPureCircuit.Instance :=
  closeUnusedInputs (subdivide (separateInputs (eliminateNor x)))

def recover : PureCircuit.Instance × RestrictedPureCircuit.Answer → PureCircuit.Answer
  | (x, .assignment values) =>
    if x.validBase then .assignment (values.take x.nodes.length) else .invalidInstance
  | (_, .invalidInstance) => .invalidInstance

theorem build_valid (x : PureCircuit.Instance) (valid : x.validBase = true) : (build x).valid = true := by
  have nor := eliminateNor_valid x valid
  exact subdivide_close_valid _ (separateInputs_valid _ nor)
    (separateInputs_permitted _ (eliminateNor_permitted x valid)) (separateInputs_unique _ nor)

theorem correct (x : PureCircuit.Instance) (a : RestrictedPureCircuit.Answer)
    (accepted : RestrictedPureCircuit.IsSolution (build x) a) : PureCircuit.IsSolution x (recover (x, a)) := by
  by_cases valid : x.validBase = true
  · cases a with
    | invalidInstance => simp [RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check,
        build_valid x valid] at accepted
    | assignment values =>
      let nor := eliminateNor x
      let fanout := separateInputs nor
      let split := subdivide fanout
      let closedValues := restrictClosedAssignment (split, values)
      let splitValues := subdivideAssignment (fanout, closedValues)
      let fanoutValues := fanoutAssignment (nor, splitValues)
      have norValid := eliminateNor_valid x valid
      have afterSplit := subdivide_close_recovers fanout (separateInputs_valid nor norValid) values accepted
      have afterFanout := separateInputs_recovers nor norValid splitValues afterSplit.1 afterSplit.2
      have original := eliminateNor_recovers x valid fanoutValues afterFanout.1 afterFanout.2
      have hSource : x.nodes.length ≤ nor.nodes.length := by simp [nor, eliminateNor]
      have hFanout : nor.nodes.length ≤ fanout.nodes.length := by simp [fanout, separateInputs]
      have hSplit : fanout.nodes.length ≤ split.circuit.nodes.length := by
        simp only [split, subdivide, List.length_replicate]
        omega
      have trimmedEq : restrictNorAssignment (x, fanoutValues) = values.take x.nodes.length := by
        change (((values.take split.circuit.nodes.length).take fanout.nodes.length).take
          nor.nodes.length).take x.nodes.length = _
        simp only [List.take_take, min_eq_left hSplit, min_eq_left hFanout, min_eq_left hSource]
      rw [trimmedEq] at original
      simpa only [recover, valid, ↓reduceIte] using original
  · cases a <;> simp [recover, PureCircuit.IsSolution, PureCircuit.check, valid]

ptime_compile_compact recover

end TFNP.PureCircuitToRestrictedPureCircuit

namespace TFNP

open PureCircuitToRestrictedPureCircuit PTime.Encoding in
def pureCircuitToRestrictedPureCircuitReduction : Reduction PureCircuit.problem RestrictedPureCircuit.problem :=
  Reduction.ofCompiled build recover
    ⟨RestrictedPureCircuit.closeUnusedInputs_tm_certificate.comp
      (RestrictedPureCircuit.subdivide_tm_certificate.comp
        (PureCircuit.separateInputs_tm_certificate.comp PureCircuit.eliminateNor_tm_certificate))⟩
    (PairInput.ofCanonical PureCircuit.checkInputEncoding (by
      intro x a
      change constructor 0 (PureCircuit.Instance.binaryEncoding.encode x ++
        (PureCircuit.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]
      rfl))
    ⟨recover_tm_certificate⟩ correct

end TFNP
