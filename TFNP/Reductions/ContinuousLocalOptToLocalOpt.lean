import TFNP.Reductions.ContinuousLocalOptToLocalOpt.CircuitSynthesis
import TFNP.Reductions.ContinuousLocalOptToLocalOpt.WitnessProgram
import TFNP.Core.Composition

/-!
# Continuous local optimization reduces to circuit local search

Round each updated point to a binary grid and quantize the potential
in units of half the tolerance. A local optimum of the discrete search
either meets the continuous tolerance or gives a potential Lipschitz
violation between the update and the rounded update.

## References

Daskalakis and Papadimitriou, Theorems 2.1 and 2.3 of
[Continuous Local Search](https://people.csail.mit.edu/costis/CLS.pdf).
-/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.Encoding PTime.TM

private def selectData (x : Instance) : InstanceData := x.data

ptime_compile_compact selectData

private noncomputable def mapToLocalOpt (x : Instance) : LocalOpt.Instance :=
  synthesizedLocalOpt (selectData x)

private theorem reduction_correct (x : Instance) (a : LocalOpt.Answer)
    (accepted : LocalOpt.IsSolution (mapToLocalOpt x) a) :
    IsSolution x (localWitnessProgram (x,a)) := by
  cases valid : x.valid with
  | false =>
    rw [localWitnessProgram_invalid x valid a]
    simp [IsSolution,checkBounded,valid]
  | true =>
    let d := x.data
    let y := synthesizedLocalOpt d
    have hValid : y.valid = true := synthesizedLocalOpt_valid d
    change LocalOpt.IsSolution y a at accepted
    cases a with
    | invalidInstance => simp [LocalOpt.IsSolution,LocalOpt.check,hValid] at accepted
    | vertex bits =>
      simp only [LocalOpt.IsSolution,LocalOpt.check,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at accepted
      have nextWidth : y.next.inputWidth = (discreteVertexAxes d).length :=
        (synthesizedLocalOpt_eval d false (List.replicate (discreteVertexAxes d).length false) List.length_replicate).2.1
      have width := accepted.1.2.trans nextWidth
      have next : y.next.eval bits = roundedUpdate (d,bits) :=
        (synthesizedLocalOpt_eval d false bits width).2.2.2.trans (localProgram_next x valid bits)
      have wNext : (roundedUpdate (d,bits)).length = (discreteVertexAxes d).length :=
        (localProgram_next x valid bits) ▸ localProgram_length (d,false,bits)
      have costs (v : Bits) (w : v.length = (discreteVertexAxes d).length) :
          LocalOpt.costAt y v = roundedCost (d,v) := by
        unfold LocalOpt.costAt
        have eval : y.cost.eval v = localProgram (d,true,v) := (synthesizedLocalOpt_eval d true v w).2.2.2
        rw [eval]
        exact localProgram_cost_value x valid v
      have optimal := accepted.2
      rw [next,costs bits width,costs _ wNext] at optimal
      rw [localWitnessProgram_eq x valid]
      exact roundedAnswer_correct x valid bits optimal

private def localWitnessInput : PairInput Instance.binaryEncoding LocalOpt.Answer.binaryEncoding :=
  PairInput.ofCanonical localWitnessInputEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (LocalOpt.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

noncomputable def toLocalOpt : Reduction problem LocalOpt.problem :=
  Reduction.ofCompiled mapToLocalOpt localWitnessProgram
    ⟨synthesizedLocalOptCertificate.comp selectData_tm_certificate⟩
    localWitnessInput ⟨localWitnessProgramCertificate⟩ reduction_correct

end TFNP.ContinuousLocalOpt

namespace TFNP

noncomputable abbrev continuousLocalOptToLocalOptReduction := ContinuousLocalOpt.toLocalOpt

end TFNP
