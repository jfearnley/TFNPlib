import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.Recovery

/-! # The polynomial-time answer map for forward-line padding -/

namespace TFNP.ForwardLinePadding

open PTime.Encoding
open UniqueForwardEOPL (Instance)

ptime_encoding recoveryEncoding : Instance × PaddedUniqueForwardEOPL.Answer
ptime_compile_compact recover as recoverPaddedLineAnswer

def recoveryFrame : PairInput Instance.binaryEncoding PaddedUniqueForwardEOPL.Answer.binaryEncoding :=
  PairInput.ofCanonical recoveryEncoding (by
    intro x answer
    change constructor 0 (Instance.binaryEncoding.encode x ++
      (PaddedUniqueForwardEOPL.Answer.binaryEncoding.encode answer ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

end TFNP.ForwardLinePadding
