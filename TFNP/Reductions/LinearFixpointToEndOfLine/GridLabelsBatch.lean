import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledGridBatch
import TFNP.Reductions.LinearFixpointToEndOfLine.GridLabelsProgram

/-! # Evaluate all vertices of a cell in one certified batch -/

namespace TFNP.LinearFixpoint

open RationalCircuit Kuhn PTime PTime.Encoding PTime.TM

abbrev CellColorInput := Circuit × Nat × Nat × Nat × GridKey

def cellColorBatchInput (input : CellColorInput) : GridColorBatchInput :=
  let (c,mesh,den,modulus,key) := input
  let weights := (List.range (key.origin.length+1)).map fun k => vertexWeightsFor (c,key,k)
  (c,mesh,den,modulus,weights)

def cellLabelsBatch (input : CellColorInput) : List Nat :=
  gridColorBatch (cellColorBatchInput input)

theorem cellLabelsBatch_eq (c : Circuit) (mesh : Nat) (key : GridKey)
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates) (positive : 0 < mesh)
    (bound : key.origin.length ≤ c.inputs.length) :
    cellLabelsBatch (c,mesh,traceScale c mesh,traceModulus c mesh,key) =
      cellLabels (c,mesh,traceScale c mesh,traceModulus c mesh,key) := by
  rw [cellLabelsBatch,cellColorBatchInput,gridColorBatch_correct _ _ _ valid linear positive]
  · simp only [cellLabels,List.map_map]
    rfl
  · intro row member
    obtain ⟨k,_,rfl⟩ := List.mem_map.mp member
    exact vertexWeightsFor_length c key k bound

ptime_encoding cellColorInputEncoding : CellColorInput
ptime_compile cellColorBatchInput

noncomputable def cellLabelsBatchCertificate :
    @Certificate CellColorInput (fun _ => List Nat)
      cellColorInputEncoding (fun _ => colorBatchOutputEncoding) cellLabelsBatch :=
  gridColorBatchCertificate.comp cellColorBatchInput_tm_certificate

end TFNP.LinearFixpoint
