import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.BoundedDirections
import TFNP.Data.Circuit.BooleanBounds
import PTime.Number.Division

/-! # Native width bounds for the bisection state -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding PTime.SourceMeasurement PTime.Number
open PaddedUniqueForwardEOPL (Instance)

private theorem potentialWidth {x : Instance} {n : Nat} (within : n ≤ x.lastValue) :
    natBits n ≤ x.potential.outputs.length := by
  unfold natBits
  apply BinaryNat.length_le_of_value_lt
  rw [BinaryNat.toNat_ofNat]
  have exponent := Nat.two_pow_pos x.potential.outputWidth
  rw [Instance.lastValue_eq] at within
  exact Nat.lt_of_le_of_lt within (Nat.sub_lt exponent Nat.one_pos)

theorem childWidths (x : Instance) (interval : Interval) (guess : Bits) :
    (boundedChild x interval guess).first.length ≤ x.successor.inputs.length ∧
      natBits (boundedChild x interval guess).low ≤ x.potential.outputs.length ∧
      natBits (boundedChild x interval guess).span ≤ x.potential.outputs.length := by
  obtain ⟨first, low, span⟩ := boundedChild_widths x interval guess
  exact ⟨first, potentialWidth low, potentialWidth span⟩

theorem leafWidth (x : Instance) (interval : Interval) (guesses : List Bits) :
    (leafVertex x interval guesses).length ≤ x.successor.inputs.length := leafVertex_width x interval guesses

ptime_source_postcondition boundedChild using childWidths
ptime_source_postcondition leafVertex using leafWidth

end TFNP.PaddedLineBisection
