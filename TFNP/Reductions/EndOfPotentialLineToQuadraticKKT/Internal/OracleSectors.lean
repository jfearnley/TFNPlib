import PTime.TM.Pair
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleShapeCertificates
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleCircuit

/-! # Specialize the mesa oracle at all four parities -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open PTime PTime.Encoding PTime.TM

attribute [local irreducible] mesaOracleCircuit mesaOracleCircuitCertificate

abbrev MesaSector := MesaOracle × BooleanCircuit

ptime_encoding oracleParityEncoding : Bool × Bool
ptime_encoding oracleWidthParityEncoding : List Unit × Bool × Bool
ptime_encoding sectorEncoding : MesaSector

def configureOracle (input : EndOfPotentialLine.Instance × Bool × Bool) : MesaOracle :=
  ⟨input.1, mesaAddressWidth input.1, input.2.1, input.2.2⟩

noncomputable def realizeSector (source : EndOfPotentialLine.Instance) (xOdd yOdd : Bool) : MesaSector :=
  let oracle := configureOracle (source, xOdd, yOdd)
  (oracle, mesaOracleCircuit oracle)

noncomputable def realizeSectors (source : EndOfPotentialLine.Instance) : List MesaSector :=
  [realizeSector source false false,realizeSector source false true,
    realizeSector source true false,realizeSector source true true]

noncomputable def configureFixedCertificate (xOdd yOdd : Bool) :
    @Certificate EndOfPotentialLine.Instance (fun _ => MesaOracle)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => MesaOracle.binaryEncoding)
      (fun source => configureOracle (source, xOdd, yOdd)) := by
  let width : @Certificate EndOfPotentialLine.Instance (fun _ => List Unit)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => oracleWidthEncoding) mesaAddressWidth :=
    mesaAddressWidth_tm_certificate
  let parity := LinearFixpoint.constantCertificate EndOfPotentialLine.Instance.binaryEncoding
    oracleParityEncoding (xOdd, yOdd)
  let ports : @Certificate EndOfPotentialLine.Instance (fun _ => List Unit × Bool × Bool)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => oracleWidthParityEncoding)
      (fun source => (mesaAddressWidth source, xOdd, yOdd)) :=
    width.pairConstructor parity (fun _ _ => rfl)
  let frame : @Certificate EndOfPotentialLine.Instance (fun _ => EndOfPotentialLine.Instance × List Unit × Bool × Bool)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => oracleFieldsEncoding)
      (fun source => (source, mesaAddressWidth source, xOdd, yOdd)) :=
    (Certificate.identity EndOfPotentialLine.Instance.binaryEncoding).pairConstructor ports
      (fun _ _ => rfl)
  exact oracleFromFields_tm_certificate.comp frame

set_option maxHeartbeats 1500000 in
noncomputable def realizeSectorCertificate (xOdd yOdd : Bool) :
    @Certificate EndOfPotentialLine.Instance (fun _ => MesaSector)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => sectorEncoding)
      (fun source => realizeSector source xOdd yOdd) := by
  let config := configureFixedCertificate xOdd yOdd
  let circuit : @Certificate EndOfPotentialLine.Instance (fun _ => BooleanCircuit)
      EndOfPotentialLine.Instance.binaryEncoding (fun _ => BooleanCircuit.binaryEncoding)
      (fun x => mesaOracleCircuit (configureOracle (x, xOdd, yOdd))) :=
    mesaOracleCircuitCertificate.comp config
  change @Certificate EndOfPotentialLine.Instance (fun _ => MesaSector)
    EndOfPotentialLine.Instance.binaryEncoding (fun _ => sectorEncoding)
    (fun x => (configureOracle (x, xOdd, yOdd), mesaOracleCircuit (configureOracle (x, xOdd, yOdd))))
  exact config.pairConstructor circuit (fun _ _ => rfl)

end TFNP.QuadraticKKT.StaircaseSmoothing
