import TFNP.Reductions.LinearFixpointToEndOfLine.SolveIntegerRegion
import TFNP.Reductions.LinearFixpointToEndOfLine.PivotScheduleCertificate
import TFNP.Reductions.LinearFixpointToEndOfLine.CramerBatch
import TFNP.Reductions.LinearFixpointToEndOfLine.GridParameterProgram

/-! # Exact integer recovery through separately certified stages -/

namespace TFNP.LinearSystem

open LinearFixpoint PTime PTime.Encoding PTime.TM

structure IntegerRecoveryPrepared where
  original : List Rational
  scaled : ScaledSample
  residuals : List Int
  modulus : Nat
  matrix : MatrixTable Int
  pivot : PivotRequest
  correctPoint : Bool
  deriving BinaryEncoding

def prepareIntegerRecovery (input : IntegerRecoveryInput) : IntegerRecoveryPrepared :=
  let scaled := scaleSample input.sample
  let residuals := scaledResiduals (scaled,input.rows)
  let bands := generateBands (input.amplification,input.bandDenominator,input.rows.map fun _ => ())
  let chosen := firstEmptyBand (residualRationals (scaled.denominator,residuals),bands)
  let active := match chosen with
    | none => []
    | some band => tightRows (scaled.denominator,residuals,band.lower)
  let columns := input.sample.map fun _ => ()
  let matrix := input.rows.map IntegerConstraint.coefficients
  let modulus := powerFor (2,determinantWidth (columns,matrix,residuals)) - 1
  let pivot := preparePivotSearch (modulus,matrix,active,columns)
  ⟨input.sample,scaled,residuals,modulus,matrix,pivot,chosen.isSome⟩

def preparedPivotRequest (data : IntegerRecoveryPrepared) : PivotRequest := data.pivot

def preparedCramerRequest (input : IntegerRecoveryPrepared × List Pivot) : CramerInput :=
  (input.1.modulus,input.1.matrix,input.2,input.1.residuals)

def finishIntegerRecovery (input : IntegerRecoveryPrepared × CramerData) : List Rational :=
  if input.1.correctPoint then
    applyCorrections (input.1.scaled,input.2.1,input.2.2)
  else input.1.original

def integerRecoveryProgram (input : IntegerRecoveryInput) : List Rational :=
  let data := prepareIntegerRecovery input
  let pivots := scheduledPivotSearch (preparedPivotRequest data)
  let cramer := cramerBatch (preparedCramerRequest (data,pivots))
  finishIntegerRecovery (data,cramer)

theorem integerRecoveryProgram_eq (input : IntegerRecoveryInput) :
    integerRecoveryProgram input = solveIntegerRegion input := by
  unfold integerRecoveryProgram prepareIntegerRecovery preparedPivotRequest preparedCramerRequest finishIntegerRecovery
  dsimp only
  rw [scheduledPivotSearch_eq, cramerBatch_eq, powerFor_eq]
  unfold solveIntegerRegion determinantModulus dyadicModulus selectPivotsFold
  dsimp only
  cases firstEmptyBand
    (residualRationals ((scaleSample input.sample).denominator,scaledResiduals (scaleSample input.sample,input.rows)),
      generateBands (input.amplification,input.bandDenominator,input.rows.map fun _ => ())) <;> rfl

ptime_compile prepareIntegerRecovery
ptime_compile preparedPivotRequest
ptime_compile preparedCramerRequest
ptime_compile finishIntegerRecovery

ptime_encoding integerRecoveryInputEncoding : IntegerRecoveryInput
ptime_encoding integerRecoveryPreparedEncoding : IntegerRecoveryPrepared
ptime_encoding scheduledPivotsEncoding : List Pivot
ptime_encoding integerRecoveryCramerInput : IntegerRecoveryPrepared × List Pivot
ptime_encoding integerRecoveryFinishInput : IntegerRecoveryPrepared × CramerData
ptime_encoding integerRecoveryOutputEncoding : List Rational

set_option maxHeartbeats 2000000 in
noncomputable def integerRecoveryProgramCertificate :
    @Certificate IntegerRecoveryInput (fun _ => List Rational) integerRecoveryInputEncoding
      (fun _ => integerRecoveryOutputEncoding) integerRecoveryProgram := by
  let preparation := prepareIntegerRecovery_tm_certificate
  let saved := Certificate.identity integerRecoveryPreparedEncoding
  let pivots : @Certificate IntegerRecoveryPrepared (fun _ => List Pivot) integerRecoveryPreparedEncoding
      (fun _ => scheduledPivotsEncoding) (scheduledPivotSearch ∘ preparedPivotRequest) :=
    certifiedSchedule_tm_certificate.comp preparedPivotRequest_tm_certificate
  let pivotInput : PairInput integerRecoveryPreparedEncoding scheduledPivotsEncoding :=
    PairInput.ofCanonical integerRecoveryCramerInput (by
      intro data rows
      change constructor 0 (integerRecoveryPreparedEncoding.encode data ++
        (scheduledPivotsEncoding.encode rows ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let request := (pivotInput.adapt preparedCramerRequest_tm_certificate).comp (PairCertificate.pair saved pivots)
  let solved := cramerBatchCertificate.comp request
  let finalInput : PairInput integerRecoveryPreparedEncoding cramerBatchOutputEncoding :=
    PairInput.ofCanonical integerRecoveryFinishInput (by
      intro data matrix
      change constructor 0 (integerRecoveryPreparedEncoding.encode data ++
        (cramerBatchOutputEncoding.encode matrix ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let finish := finalInput.adapt finishIntegerRecovery_tm_certificate
  exact (finish.comp (PairCertificate.pair saved solved)).comp preparation

end TFNP.LinearSystem
