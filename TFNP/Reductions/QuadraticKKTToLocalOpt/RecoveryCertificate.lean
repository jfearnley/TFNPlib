import TFNP.Reductions.QuadraticKKTToLocalOpt.RecoveryProgram
import TFNP.Reductions.QuadraticKKTToLocalOpt.Certificates

/-! # PTime composition for exact quadratic grid recovery -/

namespace TFNP.QuadraticKKT.GridSearch

open PTime PTime.Encoding PTime.TM RationalCircuit LinearFixpoint LinearSystem

ptime_encoding localRecoveryEncoding : RecoveryInput
ptime_encoding sampleTraceEncoding : GridSample × List Rational
ptime_encoding preparedInputEncoding : RecoveryInput × Grid
ptime_compile_compact prepareSampleFrom as prepareSampleFrom
ptime_compile recoveryInstance as recoveryInstance
ptime_compile evaluationInput as evaluationInput
ptime_compile regionInput as regionInput
ptime_compile finishSample as finishSample

noncomputable def recoverGridCertificate :
    @Certificate RecoveryInput (fun _ => QuadraticKKT.Answer) localRecoveryEncoding
      (fun _ => QuadraticKKT.Answer.binaryEncoding) recoverGrid := by
  let traceFrame : PairInput GridSample.binaryEncoding linearTraceOutputEncoding :=
    PairInput.ofCanonical sampleTraceEncoding (by
      intro s values
      change constructor 0 (GridSample.binaryEncoding.encode s ++
        (linearTraceOutputEncoding.encode values ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let solveFrame : PairInput GridSample.binaryEncoding integerRecoveryOutputEncoding :=
    PairInput.ofCanonical sampleTraceEncoding (by
      intro s values
      change constructor 0 (GridSample.binaryEncoding.encode s ++
        (integerRecoveryOutputEncoding.encode values ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let sample := Certificate.identity GridSample.binaryEncoding
  let trace := evaluateLinearAtScaleCertificate.comp evaluationInput_tm_certificate
  let region := (traceFrame.adapt regionInput_tm_certificate).comp (PairCertificate.pair sample trace)
  let solve := integerRecoveryProgramCertificate.comp region
  let inputFrame : PairInput localRecoveryEncoding Grid.binaryEncoding :=
    PairInput.ofCanonical preparedInputEncoding (by
      intro input grid
      change constructor 0 (localRecoveryEncoding.encode input ++
        (Grid.binaryEncoding.encode grid ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let grid := prepareGrid_tm_certificate.comp recoveryInstance_tm_certificate
  let prepared := (inputFrame.adapt prepareSampleFrom_tm_certificate).comp
    (PairCertificate.pair (Certificate.identity localRecoveryEncoding) grid)
  exact ((solveFrame.adapt finishSample_tm_certificate).comp
    (PairCertificate.pair sample solve)).comp prepared

end TFNP.QuadraticKKT.GridSearch
