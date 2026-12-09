import TFNP.Reductions.NDStrongTuckerToConsensusHalving.RecoverySampling

/-! # Separate sample orientation and coordinate rounding -/

namespace TFNP.NDStrongTucker

open PTime.Encoding

abbrev CutSampleOutput := PreparedCutSamples × List Bits
abbrev OrientedSampleRows := Bool × List Bits

def sampleInstance (input : CutSampleOutput) : Instance := input.1.2.1

def sampleRows (input : CutSampleOutput) : List Bits := input.2

def sampleSelected (input : CutSampleOutput) : Bool := input.1.1

def sampleOrientation (input : CutSampleOutput) : Bool := input.1.2.2.1.recoveryOrientation input.1.2.2.2

def orientSampleRows (input : OrientedSampleRows) : List Bits := input.2.map (List.map (orientedBit input.1))

def roundSampleRows (input : Instance × List Bits) : List Bits := input.2.map (roundedPoint input.1)

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding cutSampleOutputEncoding : CutSampleOutput
ptime_encoding orientedSampleRowsEncoding : OrientedSampleRows
ptime_compile sampleInstance
ptime_compile sampleRows
ptime_compile sampleSelected
ptime_compile sampleOrientation
ptime_compile orientSampleRows
ptime_compile roundSampleRows

end TFNP.NDStrongTucker
