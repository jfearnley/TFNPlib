import TFNP.Reductions.UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.Answer

/-! # The polynomial-time pebbling answer map -/

namespace TFNP.ForwardLinePebbling

open PTime.Encoding PTime.TM UniqueForwardEOPL

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding recoveryEncoding : Instance × UniqueEndOfPotentialLine.Answer
ptime_compile_compact recover as recoverPebbleAnswer

def recoveryFrame : PairInput Instance.binaryEncoding UniqueEndOfPotentialLine.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro x a
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (UniqueEndOfPotentialLine.Answer.binaryEncoding.encode a ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

end TFNP.ForwardLinePebbling
