import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Construction

/-! # Compile the valuation construction -/

namespace TFNP.NDStrongTucker

open PTime.Encoding

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding circuitInputEncoding : CircuitInput
ptime_encoding simulationEncoding : Simulation
ptime_encoding agentInputEncoding : AgentInput
ptime_encoding recoverySeedEncoding : RecoverySeed
ptime_encoding recoveryInputEncoding : RecoveryInput
ptime_compile dimension as consensusDimension
ptime_compile makeAgents as consensusAgents
ptime_compile gateAxes as consensusGateAxes

end TFNP.NDStrongTucker
