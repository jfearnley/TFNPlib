import TFNP.Reductions.NDStrongTuckerToConsensusHalving.ConstructionPrograms

/-! # Prepare and sample the supplied Consensus Halving cuts -/

namespace TFNP.NDStrongTucker

open PTime PTime.Encoding PTime.TM

set_option maxRecDepth 10000
set_option maxHeartbeats 0

abbrev PreparedCutSamples := Bool × Instance × Layout × List Rational

def prepareCutSamples : RecoveryInput → PreparedCutSamples
  | (gates, x, .cuts cuts) => (valid x, x, ⟨x.bounds.length, gates.length⟩, cuts)
  | (gates, x, .invalidInstance) => (false, x, ⟨x.bounds.length, gates.length⟩, [])

def readCutSamples (input : PreparedCutSamples) : List Bits :=
  if input.1 then samplesOnAxes input.2.1 input.2.2.1 input.2.2.2 else []

ptime_encoding preparedCutSamplesEncoding : PreparedCutSamples
ptime_encoding cutSampleListEncoding : List Bits
ptime_compile prepareCutSamples as prepareConsensusCutSamples
ptime_compile readCutSamples as sampleConsensusCuts

end TFNP.NDStrongTucker
