import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleCertificate
import TFNP.Data.Circuit.ProgramCircuit

/-! # Specialize the certified mesa oracle to a Boolean circuit -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open PTime PTime.Encoding PTime.TM PTime.TM.Runtime BooleanCircuit

ptime_compile MesaOracle.axes as mesaInputAxes
ptime_compile MesaOracle.outputs as mesaOutputAxes

private noncomputable def oracleRawCertificate :
    @Certificate (MesaOracle × Bits) (fun _ => Bits) mesaOracleInputEncoding
      (fun _ => Raw.encoding) evaluateMesaOracle :=
  (Raw.deserializeBoolList vertexEncoding vertex_encode).comp evaluateMesaOracle_tm_certificate

private def oraclePorts (oracle : MesaOracle) : ProgramCircuit.Ports :=
  ProgramCircuit.pairPorts (MesaOracle.binaryEncoding.encode oracle,oracle.axes,oracle.outputs)

noncomputable def mesaOracleCircuit (oracle : MesaOracle) : BooleanCircuit :=
  ProgramCircuit.specialize oracleRawCertificate (oraclePorts oracle)

private theorem oracleInput_layout (o : MesaOracle) (w : Bits) :
    mesaOracleInputEncoding.encode (o,w) = (oraclePorts o).header ++ encodeList encodeBool w := by
  change constructor 0 (MesaOracle.binaryEncoding.encode o ++ (vertexEncoding.encode w ++ [])) = _
  simp only [constructor,encodeNat_zero,vertex_encode,oraclePorts,ProgramCircuit.pairPorts,
    List.append_nil,List.cons_append,List.nil_append]

theorem mesaOracleCircuit_correct (o : MesaOracle) (w : Bits) (width : w.length = o.axes.length) :
    (mesaOracleCircuit o).valid = true ∧ (mesaOracleCircuit o).inputWidth = o.axes.length ∧
      (mesaOracleCircuit o).outputWidth = o.outputs.length ∧ (mesaOracleCircuit o).eval w = evaluateMesaOracle (o,w) :=
  ProgramCircuit.specialize_correct oracleRawCertificate (oraclePorts o) o w width
    (evaluateMesaOracle_length (o,w)) (oracleInput_layout o w)

noncomputable def mesaOracleCircuitCertificate :
    @Certificate MesaOracle (fun _ => BooleanCircuit) MesaOracle.binaryEncoding
      (fun _ => BooleanCircuit.binaryEncoding) mesaOracleCircuit :=
  (ProgramCircuit.specializeCertificate oracleRawCertificate).comp
    (ProgramCircuit.pairPortsCertificate MesaOracle.binaryEncoding MesaOracle.axes MesaOracle.outputs
      mesaInputAxes_tm_certificate mesaOutputAxes_tm_certificate)

end TFNP.QuadraticKKT.StaircaseSmoothing
