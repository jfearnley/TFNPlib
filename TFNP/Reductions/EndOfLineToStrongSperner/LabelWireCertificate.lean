import TFNP.Reductions.EndOfLineToStrongSperner.FoldLabelCertificate
import TFNP.Reductions.EndOfLineToStrongSperner.LabelCoordinatesProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.GridMachineInterface

/-! # A wire-list program with raw Boolean output -/

namespace TFNP.PlanarPath

open PTime PTime.Encoding PTime.TM

theorem labelSignsEncoding_encode (bits : Bits) : labelSignsEncoding.encode bits = encodeList encodeBool bits := by
  induction bits with
  | nil => rfl
  | cons b tail ih =>
    change constructor 1 (encodeBool b ++ (labelSignsEncoding.encode tail ++ [])) = _
    rw [ih,List.append_nil]
    rfl

def labelWirePrefix (x : EndOfLine.Instance) : Bits := false :: EndOfLine.Instance.binaryEncoding.encode x

theorem labelWireInput_eq (x : EndOfLine.Instance) (wires : Bits) :
    labelWireInputEncoding.encode (x,wires) = labelWirePrefix x ++ encodeList encodeBool wires := by
  change constructor 0 (EndOfLine.Instance.binaryEncoding.encode x ++ (labelSignsEncoding.encode wires ++ [])) = _
  simp only [constructor,encodeNat_zero,labelWirePrefix,labelSignsEncoding_encode,List.append_nil,List.cons_append,List.nil_append]

set_option maxHeartbeats 1200000 in
noncomputable def foldedWireLabelCertificate :
    @Certificate LabelWireInput (fun _ => Bits) labelWireInputEncoding (fun _ => Raw.encoding) foldedWireLabel := by
  let read : @Certificate LabelWireInput (fun _ => FoldedPointInput) labelWireInputEncoding
      (fun _ => foldedCoordinateInputEncoding) labelCoordinates := labelCoordinates_tm_certificate
  let signs : @Certificate LabelWireInput (fun _ => Bits) labelWireInputEncoding
      (fun _ => labelSignsEncoding) foldedWireLabel := by
    change @Certificate LabelWireInput (fun _ => Bits) labelWireInputEncoding
      (fun _ => labelSignsEncoding) (compactFoldedPathLabel ∘ labelCoordinates)
    exact compactFoldedPathLabelCertificate.comp read
  let deserialize : @Certificate Bits (fun _ => Bits) labelSignsEncoding
      (fun _ => Raw.encoding) id := Raw.deserializeBoolList labelSignsEncoding labelSignsEncoding_encode
  exact deserialize.comp signs

end TFNP.PlanarPath
