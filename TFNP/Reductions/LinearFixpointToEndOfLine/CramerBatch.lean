import TFNP.Reductions.LinearFixpointToEndOfLine.CramerDriver
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantBatch

/-! # Prepare the basis and all replaced-column systems together -/

namespace TFNP.LinearSystem

open PTime PTime.Encoding PTime.TM

abbrev CramerInput := Nat × MatrixTable Int × List Pivot × List Int
abbrev CramerMatrices := Nat × List Unit × List (MatrixTable Int)

def cramerMatrices (input : CramerInput) : CramerMatrices :=
  let (modulus,source,pivots,residuals) := input
  let axes := pivots.map fun _ => ()
  let basis := pivotMatrix source pivots
  let rhs := pivots.map fun p => residuals[p.1]?.getD 0
  let matrices := pivots.zipIdx.map fun (_,j) => replaceColumn (basis,j,rhs)
  (modulus,axes,basis :: matrices)

def cramerFromBatch (input : CramerInput × List Int) : CramerData :=
  let ((_,_,pivots,_),values) := input
  (values.headD 0, (pivots.map Prod.snd).zip values.tail)

def cramerBatch (input : CramerInput) : CramerData :=
  cramerFromBatch (input,determinantBatch (cramerMatrices input))

theorem cramerBatch_eq (input : CramerInput) : cramerBatch input = computeCramerData input := by
  rcases input with ⟨modulus,source,pivots,residuals⟩
  unfold cramerBatch cramerMatrices
  rw [determinantBatch_eq,List.map_cons]
  simp only [cramerFromBatch,computeCramerData,List.headD_cons,List.tail_cons]
  congr 1
  apply List.ext_getElem
  · simp only [List.length_zip,List.length_map,List.length_zipIdx,Nat.min_self]
  · intro i h hi
    simp only [List.getElem_zip,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]

ptime_compile cramerMatrices
ptime_compile cramerFromBatch

ptime_encoding cramerBatchInputEncoding : CramerInput
ptime_encoding cramerBatchValuesEncoding : List Int
ptime_encoding cramerBatchFinishEncoding : CramerInput × List Int
ptime_encoding cramerBatchOutputEncoding : CramerData

set_option maxHeartbeats 1600000 in
noncomputable def cramerBatchCertificate :
    @Certificate CramerInput (fun _ => CramerData)
      cramerBatchInputEncoding (fun _ => cramerBatchOutputEncoding) cramerBatch := by
  let values : @Certificate CramerInput (fun _ => List Int) cramerBatchInputEncoding
      (fun _ => cramerBatchValuesEncoding) (determinantBatch ∘ cramerMatrices) :=
    certifiedDeterminantBatch_tm_certificate.comp cramerMatrices_tm_certificate
  let keep := Certificate.identity cramerBatchInputEncoding
  let join : PairInput cramerBatchInputEncoding cramerBatchValuesEncoding :=
    PairInput.ofCanonical cramerBatchFinishEncoding (by
      intro input computed
      change constructor 0 (cramerBatchInputEncoding.encode input ++
        (cramerBatchValuesEncoding.encode computed ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let finish : @Certificate (CramerInput × List Int) (fun _ => CramerData)
      (pairEncoding cramerBatchInputEncoding cramerBatchValuesEncoding)
      (fun _ => cramerBatchOutputEncoding) cramerFromBatch :=
    join.adapt cramerFromBatch_tm_certificate
  exact finish.comp (PairCertificate.pair keep values)

end TFNP.LinearSystem
