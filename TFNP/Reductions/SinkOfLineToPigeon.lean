import TFNP.Reductions.EndOfLineToPigeon

/-!
# SinkOfLine to Pigeon

Reuse the redirecting circuit and recovery map from EndOfLine to Pigeon.
When zero fails the successor-then-predecessor test, zero is the answer.
Otherwise the circuit omits zero, and every collision contains an input
that fails that test.

## References

The construction strengthens the library's EndOfLine-to-Pigeon reduction
for the SinkOfLine variant in Ghentiyala and Li, Definition 2.9 of
[Hierarchies within TFNP: building blocks and collapses](https://eccc.weizmann.ac.il/report/2025/123/revision/1/download).
-/

namespace TFNP

open EndOfLineToPigeon in
def sinkOfLineToPigeonReduction : Reduction SinkOfLine.problem Pigeon.problem where
  map := build
  recover := recover
  map_certified := endOfLineToPigeonReduction.map_certified
  recover_certified := endOfLineToPigeonReduction.recover_certified
  correct x a := sinkOfLine_correct_of_eval x (build x) (build_correct x) a

end TFNP
