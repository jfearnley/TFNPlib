import TFNP.Reductions.SinkOfDagOrEndOfLineToEndOfPotentialLine.NetworkTransitionCertificate
import TFNP.Reductions.LinearFixpointToEndOfLine.GridMachineInterface

/-! # Fixed wire framing for the ranked network machine -/

namespace TFNP.PathCompression

open PTime PTime.Encoding PTime.TM

def networkPrefix (data : NetworkData) (potential outgoing : Bool) : Bits :=
  [false] ++ (NetworkData.binaryEncoding.encode data ++ [false,potential]) ++ [false,outgoing]

theorem networkProgramInput_eq (data : NetworkData) (potential outgoing : Bool) (wires : Bits) :
    networkProgramInputEncoding.encode (data,potential,outgoing,wires) =
      networkPrefix data potential outgoing ++ encodeList encodeBool wires := by
  change constructor 0 (NetworkData.binaryEncoding.encode data ++
    (constructor 0 (encodeBool potential ++
      (constructor 0 (encodeBool outgoing ++ (vertexEncoding.encode wires ++ [])) ++ [])) ++ [])) = _
  have wire (w : Bits) : vertexEncoding.encode w = encodeList encodeBool w :=
    LinearFixpoint.gridTransitionOutputEncoding_agrees w
  simp only [constructor,encodeNat_zero,networkPrefix,encodeBool,wire,
    List.append_nil,List.cons_append,List.nil_append,List.append_assoc]

noncomputable def networkRawCertificate :
    @Certificate NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding (fun _ => Raw.encoding)
      networkTransitionProgram := by
  let program : @Certificate NetworkProgramInput (fun _ => Bits) networkProgramInputEncoding
      (fun _ => LinearFixpoint.gridTransitionOutputEncoding) networkTransitionProgram := networkTransitionProgram_tm_certificate
  exact (Raw.deserializeBoolList LinearFixpoint.gridTransitionOutputEncoding
    LinearFixpoint.gridTransitionOutputEncoding_agrees).comp program

end TFNP.PathCompression
