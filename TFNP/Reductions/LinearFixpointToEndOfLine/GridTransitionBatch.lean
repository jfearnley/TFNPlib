import TFNP.Reductions.LinearFixpointToEndOfLine.GridLabelsBatch
import TFNP.Reductions.LinearFixpointToEndOfLine.GridTransitionProgram

/-! # Compose the grid transition certificate from checked stages -/

namespace TFNP.LinearFixpoint

open RationalCircuit Kuhn PTime PTime.Encoding PTime.TM

abbrev GridTransitionInput := Circuit × Bool × Bits

structure GridTransitionData where
  key : GridKey
  width : List Unit
  axes : List Unit
  side : Nat
  outgoing : Bool
  original : Bits
  useGrid : Bool
  deriving BinaryEncoding

abbrev GridTransitionPrepared := GridTransitionData × CellColorInput

def prepareGridTransition (input : GridTransitionInput) : GridTransitionPrepared :=
  let (c,outgoing,wires) := input
  let (mesh,den,modulus) := scaleParameters c
  let width := gridTicks c
  let side := c.inputs.length*mesh
  let key := unpackKey (c.inputs,width,wires)
  let accepted := !c.inputs.isEmpty &&
    (packKey (c.inputs,width,key) == wires && GridKey.check (key,c.inputs.length,side))
  (⟨key,width,c.inputs,side,outgoing,wires,accepted⟩,(c,mesh,den,modulus,key))

def finishGridTransition (input : GridTransitionData × List Nat) : Bits :=
  let (data,colors) := input
  if data.useGrid then
    let next := GridKey.stepFromLabels (data.key,data.axes.length,data.side,data.outgoing,colors)
    packKey (data.axes,data.width,next)
  else data.original

def gridTransitionBatchProgram (input : GridTransitionInput) : Bits :=
  let (data,cell) := prepareGridTransition input
  finishGridTransition (data,cellLabelsBatch cell)

theorem gridTransitionBatchProgram_eq (c : Circuit) (valid : c.valid = true)
    (linear : LinearBlock 0 c.gates) (outgoing : Bool) (wires : Bits) :
    gridTransitionBatchProgram (c,outgoing,wires) = gridTransition c wires outgoing := by
  rw [← gridTransitionProgram_eq c valid linear]
  unfold gridTransitionBatchProgram prepareGridTransition gridTransitionProgram finishGridTransition
  dsimp only
  rw [scaleParameters_eq]
  dsimp only
  cases c.inputs.isEmpty
  · simp only [Bool.not_false,Bool.true_and,Bool.false_eq_true,↓reduceIte]
    split
    · rename_i accepted
      have checked := (Bool.and_eq_true_iff.mp accepted).2
      have width : (unpackKey (c.inputs,gridTicks c,wires)).origin.length ≤ c.inputs.length := by
        simp only [GridKey.check,Bool.and_eq_true,decide_eq_true_eq] at checked
        exact checked.1.1
      rw [cellLabelsBatch_eq c (gridMesh c) _ valid linear (gridMesh_positive c) width]
    · rfl
  · simp only [Bool.not_true,Bool.false_and,Bool.false_eq_true,↓reduceIte]

private def savedGridData (input : GridTransitionPrepared) : GridTransitionData := input.1
private def preparedCell (input : GridTransitionPrepared) : CellColorInput := input.2

ptime_encoding gridTransitionInputEncoding : GridTransitionInput
ptime_encoding gridTransitionPreparedEncoding : GridTransitionPrepared
ptime_encoding gridTransitionDataEncoding : GridTransitionData
ptime_encoding gridTransitionFinishEncoding : GridTransitionData × List Nat
ptime_encoding gridTransitionOutputEncoding : Bits

ptime_compile prepareGridTransition
ptime_compile savedGridData
ptime_compile preparedCell
ptime_compile finishGridTransition

set_option maxHeartbeats 1600000 in
noncomputable def gridTransitionBatchCertificate :
    @Certificate GridTransitionInput (fun _ => Bits)
      gridTransitionInputEncoding (fun _ => gridTransitionOutputEncoding) gridTransitionBatchProgram := by
  let labels : @Certificate GridTransitionPrepared (fun _ => List Nat) gridTransitionPreparedEncoding
      (fun _ => colorBatchOutputEncoding) (cellLabelsBatch ∘ preparedCell) :=
    cellLabelsBatchCertificate.comp preparedCell_tm_certificate
  let packed := PairCertificate.pair savedGridData_tm_certificate labels
  let finishInput : PairInput gridTransitionDataEncoding colorBatchOutputEncoding :=
    PairInput.ofCanonical gridTransitionFinishEncoding (by
      intro snapshot colors
      change constructor 0 (gridTransitionDataEncoding.encode snapshot ++
        (colorBatchOutputEncoding.encode colors ++ [])) = _
      simp only [constructor,encodeNat_zero,List.append_nil,List.cons_append,List.nil_append])
  let finish : @Certificate (GridTransitionData × List Nat) (fun _ => Bits)
      (pairEncoding gridTransitionDataEncoding colorBatchOutputEncoding)
      (fun _ => gridTransitionOutputEncoding) finishGridTransition :=
    finishInput.adapt finishGridTransition_tm_certificate
  exact (finish.comp packed).comp prepareGridTransition_tm_certificate

end TFNP.LinearFixpoint
