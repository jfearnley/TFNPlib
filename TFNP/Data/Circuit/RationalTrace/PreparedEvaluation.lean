import TFNP.Data.Circuit.Boolean
import TFNP.Data.Circuit.RationalTrace.ScaledEvaluation

/-! # Certified normalized traces with a supplied denominator and modulus -/

namespace TFNP.LinearFixpoint

open RationalCircuit PTime PTime.Encoding PTime.TM

ptime_encoding wireNumbersEncoding : List Int

abbrev LinearTraceInput := Circuit × List Rational × Nat × Nat

def finishLinearEvaluation (input : LinearTraceInput × List Int) : List Rational :=
  (scaledValues input.1.2.2.1 input.2).map Rational.normalize

ptime_encoding linearTraceInputEncoding : LinearTraceInput
ptime_encoding linearTraceFinishEncoding : LinearTraceInput × List Int
ptime_encoding linearTraceOutputEncoding : List Rational

ptime_compile finishLinearEvaluation

set_option maxHeartbeats 1600000 in
noncomputable def evaluatePreparedTraceCertificate :
    @Certificate LinearTraceInput (fun _ => List Rational)
      linearTraceInputEncoding (fun _ => linearTraceOutputEncoding)
      (fun prepared => finishLinearEvaluation (prepared,evaluateScaled prepared)) := by
  let keep := Certificate.identity linearTraceInputEncoding
  let pair : PairInput linearTraceInputEncoding wireNumbersEncoding :=
    PairInput.ofCanonical linearTraceFinishEncoding (by
      intro args nums
      change constructor 0 (linearTraceInputEncoding.encode args ++
        (wireNumbersEncoding.encode nums ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let finish : @Certificate (LinearTraceInput × List Int) (fun _ => List Rational)
      (pairEncoding linearTraceInputEncoding wireNumbersEncoding)
      (fun _ => linearTraceOutputEncoding) finishLinearEvaluation :=
    pair.adapt finishLinearEvaluation_tm_certificate
  exact finish.comp (PairCertificate.pair keep certifiedScaledEvaluation_tm_certificate)

end TFNP.LinearFixpoint
