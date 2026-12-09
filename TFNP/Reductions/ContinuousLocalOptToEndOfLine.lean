import TFNP.Core.Composition
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.AnswerProgram
import TFNP.Reductions.ContinuousLocalOptToEndOfLine.CircuitSynthesis

/-!
# Continuous local optimization reduces to EndOfLine

The displacement coloring of the clamped update defines an oriented Kuhn grid.
A fully colored cell supplies a Lipschitz violation or a point whose update
has sufficiently small displacement. Testing its potential gives the
remaining two answer alternatives.

## References

Fearnley, Goldberg, Hollender and Savani, Proposition 7 and Appendix A of
[The Complexity of Gradient Descent](https://arxiv.org/pdf/2011.01929),
use approximate fixed points and Lipschitz violations for PPAD membership.
Kuhn's [Simplicial approximation of fixed points](https://doi.org/10.1073/pnas.61.4.1238)
supplies the grid geometry.
-/

namespace TFNP.ContinuousLocalOpt

open PTime PTime.Encoding PTime.TM Kuhn

private def selectedData (x : Instance) : InstanceData := x.data
private noncomputable def build (x : Instance) : EndOfLine.Instance := synthesizedDisplacement (selectedData x)

private def witnessData (input : Instance × EndOfLine.Answer) : DisplacementAnswerInput :=
  let (x,answer) := input
  (x,match answer with | .invalidInstance => [] | .vertex wires => wires)

private def recover (input : Instance × EndOfLine.Answer) : Answer := displacementAnswerProgram (witnessData input)

private theorem endpoint (x : Instance) (valid : x.valid = true) (wires : Bits)
    (accepted : EndOfLine.IsSolution (build x) (.vertex wires)) :
    ∃ cell : GridCell 3 (displacementSide x.data),
      decodeGridBits 3 (displacementSide x.data) (displacementSlotWidth x.data) wires = some cell ∧
      cell.dimension = 3 ∧ (cell.simplex.labels ((displacementFamily x.data).color cell.dimension cell.bound)).Panchromatic := by
  let d := x.data
  let y := build x
  let zero := List.replicate (displacementWireWidth d) false
  have targetWidth : y.successor.inputWidth = displacementWireWidth d :=
    (synthesizedDisplacement_circuit x valid true zero (List.length_replicate ..)).2.1
  have origin : y.zero = zero := by
    change y.successor.inputs.map (Function.const Unit false) = _
    rw [List.map_const]
    exact congrArg (fun n => List.replicate n false) targetWidth
  have h := accepted
  simp only [EndOfLine.IsSolution,EndOfLine.check,Bool.and_eq_true,Bool.or_eq_true,
    Bool.not_eq_true',beq_eq_false_iff_ne,beq_iff_eq] at h
  have size := h.1.2.trans targetWidth
  have preserved (outgoing : Bool) : (displacementStep d wires outgoing).length = displacementWireWidth d :=
    (displacementStep_length d wires outgoing).trans size
  have next (w : Bits) (h : w.length = displacementWireWidth d) : y.successor.eval w = displacementStep d w true :=
    (synthesizedDisplacement_circuit x valid true w h).2.2.2
  have prev (w : Bits) (h : w.length = displacementWireWidth d) : y.predecessor.eval w = displacementStep d w false :=
    (synthesizedDisplacement_circuit x valid false w h).2.2.2
  rcases h.2 with back | ⟨other,forward⟩
  · change y.predecessor.eval (y.successor.eval wires) ≠ wires at back
    rw [next wires size,prev _ (preserved true)] at back
    have other : wires ≠ zero := by
      intro equal
      exact back (equal ▸ displacementStep_source_back d)
    exact displacementStep_colored d wires true other back
  · change wires ≠ y.zero at other
    change y.successor.eval (y.predecessor.eval wires) ≠ wires at forward
    rw [prev wires size,next _ (preserved false)] at forward
    have notZero : wires ≠ zero := fun eq => other (eq.trans origin.symm)
    exact displacementStep_colored d wires false notZero forward

private theorem correct (x : Instance) (a : EndOfLine.Answer) (accepted : EndOfLine.IsSolution (build x) a) :
    IsSolution x (recover (x,a)) := by
  cases valid : x.valid with
  | false =>
    change IsSolution x (displacementAnswerProgram (x,(witnessData (x,a)).2))
    rw [displacementAnswerProgram_invalid x valid]
    simp [IsSolution,checkBounded,valid]
  | true =>
    have targetValid : (build x).valid = true := synthesizedDisplacement_valid x valid
    cases a with
    | invalidInstance => simp [EndOfLine.IsSolution,EndOfLine.check,targetValid] at accepted
    | vertex wires =>
      obtain ⟨cell,decoded,full,colors⟩ := endpoint x valid wires accepted
      change IsSolution x (displacementAnswerProgram (x,wires))
      rw [displacementAnswerProgram_eq x valid,displacementWireKey_correct _ _ cell decoded]
      exact cellAnswer_correct x valid cell full colors

ptime_encoding displacementWitnessEncoding : Instance × EndOfLine.Answer
ptime_compile_compact [selectedData, witnessData]

private def witnessInput : PairInput Instance.binaryEncoding EndOfLine.Answer.binaryEncoding :=
  PairInput.ofCanonical displacementWitnessEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++ (EndOfLine.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])

/-- The typed polynomial-time reduction from continuous local optimization. -/
noncomputable def toEndOfLine : Reduction problem EndOfLine.problem :=
  Reduction.ofCompiled build recover ⟨synthesizedDisplacementCertificate.comp selectedData_tm_certificate⟩
    witnessInput ⟨displacementAnswerCertificate.comp witnessData_tm_certificate⟩ correct

end TFNP.ContinuousLocalOpt

namespace TFNP

noncomputable abbrev continuousLocalOptToEndOfLineReduction := ContinuousLocalOpt.toEndOfLine

end TFNP
