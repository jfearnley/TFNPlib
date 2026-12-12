import TFNP.Problems.QuadraticKKT.Verifier
import TFNP.Reductions.QuadraticKKTToLinearFixpoint.Circuit

/-!
# Quadratic KKT reduces to a linear fixed point

A KKT point of a quadratic over the unit box is exactly a fixed point of
the clamped gradient step. The circuit subtracts the affine gradient and
LinearFixpoint supplies the output clamp.
-/

namespace TFNP.QuadraticKKT

open PTime.Encoding RationalCircuit

def recover : Instance × LinearFixpoint.Answer → Answer
  | (g, .fixedPoint point _) => if g.valid then .point point else .invalidInstance
  | (_, .invalidInstance) => .invalidInstance

ptime_encoding recoveryEncoding : Instance × LinearFixpoint.Answer

ptime_compile_compact build as buildQuadraticDescent
ptime_compile recover

private theorem recover_correct (g : Instance) (a : LinearFixpoint.Answer)
    (accepted : LinearFixpoint.IsSolution (build g) a) : IsSolution g (recover (g, a)) := by
  by_cases valid : g.valid = true
  · cases a with
    | invalidInstance =>
      have h := build_valid g valid
      simp [LinearFixpoint.IsSolution, LinearFixpoint.check, h] at accepted
    | fixedPoint p trace =>
      have ⟨_, width, inBox, fixed⟩ := LinearFixpoint.checked_fixedPoint accepted
      change p.length = (descentCircuit g).inputs.length at width
      have shape := width.trans (descentCircuit_inputCount g)
      have canonical : p.all Rational.valid = true := by
        apply List.all_eq_true.mpr
        intro q hq
        obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp hq
        have good := ((ContinuousLocalOpt.inUnit_iff _).mp (inBox i hi)).1
        simpa only [RationalCircuit.read, List.getElem?_eq_getElem hi, Option.getD_some] using good
      have evaluated := (descentCircuit g).evaluated p (descentCircuit_valid g valid) width.symm canonical
      have bound : (Answer.point p).encodedLength ≤ g.cutoff := by
        have checks := accepted
        simp only [LinearFixpoint.IsSolution, LinearFixpoint.check, Bool.and_eq_true, decide_eq_true_eq] at checks
        have pointLen : pointSize p = ContinuousLocalOpt.rationalListLength p := by
          rw [pointSize_eq, ContinuousLocalOpt.rationalListLength_eq]
          rfl
        change 3 + pointSize p ≤ _
        rw [pointLen]
        exact (Nat.le_add_right _ _).trans (checks.2.trans (build_cutoff g))
      simp only [recover, valid, ↓reduceIte]
      refine (isSolution_point_iff _ _).mpr ⟨valid, shape, fun i hi => ?_, bound⟩
      obtain ⟨qValid, lower, upper⟩ := (ContinuousLocalOpt.inUnit_iff _).mp (inBox i hi)
      refine ⟨qValid, lower, upper, (coordinateKKT_iff_clamp lower upper).mpr ?_⟩
      have step := fixed i hi
      change (read p i).toRat =
        (ContinuousLocalOpt.onOutput (descentCircuit g) ((descentCircuit g).evaluate p) i).toRat at step
      unfold ContinuousLocalOpt.onOutput at step
      have valueValid := (descentCircuit g).evaluated_read_valid p
        ((descentCircuit g).outputs[i]?.getD 0)
      rw [ContinuousLocalOpt.clamp_eq ((Rational.valid_iff _).mp valueValid).1,
        descentCircuit_evaluated g valid evaluated (shape ▸ hi)] at step
      exact step.symm
  · cases a <;> simp [IsSolution, recover, valid, check]

end TFNP.QuadraticKKT

namespace TFNP

open PTime.Encoding QuadraticKKT

noncomputable def quadraticKKTToLinearFixpointReduction :
    Reduction QuadraticKKT.problem LinearFixpoint.problem :=
  let input : PairInput Instance.binaryEncoding LinearFixpoint.Answer.binaryEncoding :=
    PairInput.ofCanonical recoveryEncoding (by
      intro g a
      change constructor 0 (Instance.binaryEncoding.encode g ++
        (LinearFixpoint.Answer.binaryEncoding.encode a ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  Reduction.ofCompiled build recover ⟨buildQuadraticDescent_tm_certificate⟩ input ⟨recover_tm_certificate⟩ recover_correct

end TFNP
