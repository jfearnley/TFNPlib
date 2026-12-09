import TFNP.Data.Circuit.Boolean
import TFNP.Data.Circuit.RationalTrace.BoundedWeightEvaluation

/-! # PTime certificate for bounded multiplication-weight evaluation -/

namespace TFNP.RationalCircuit

open PTime PTime.Encoding PTime.TM

ptime_compile prepareWeightEvaluation as prepareWeightEvaluation
ptime_compile finishWeightEvaluation as finishWeightEvaluation

noncomputable def boundedWeightsCertificate :
    @Certificate Circuit (fun _ => List Nat) Circuit.binaryEncoding (fun _ => outputPortsEncoding)
      boundedWeights :=
  finishWeightEvaluation_tm_certificate.comp
    (certifiedScaledEvaluation_tm_certificate.comp prepareWeightEvaluation_tm_certificate)

end TFNP.RationalCircuit
