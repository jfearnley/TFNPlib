import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantCapacity
import PTime.Compile

/-!
# Polynomial-time modular determinants

Bound the encoded accumulator of the Bird recurrence by the fixed axis
list and the input modulus. The signed entries are reduced after each
round, so the bound holds throughout the fold.
-/

namespace TFNP.LinearSystem

set_option ptime.aara.maxSizeDegree 2
ptime_source_fold_profile flatDeterminant for certifiedFlatDeterminant at flatTick as flatDetLoop

open PTime SourceMeasurement

private def encodedPositions (xs : List Nat) : Nat :=
  (certifiedFlatDeterminant_graph.sourceFold.type5.value xs).size

private def encodedCell (x : Cell) : Nat :=
  (certifiedFlatDeterminant_graph.sourceFold.type9.value x).size

private theorem positionSize_eq (xs : List Nat) : encodedPositions xs = birdPositionSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + ((1 + natBits x) + (encodedPositions xs + 0)) = 2 + natBits x + birdPositionSize xs
    omega

private theorem cellSize_eq (x : Cell) : encodedCell x = birdCellSize x := by
  rcases x with ⟨i,j,a⟩
  change 1 + ((1 + natBits i) + ((1 + ((1 + natBits j) + ((1 + intBits a) + 0))) + 0)) =
    5 + natBits i + natBits j + intBits a
  omega

private theorem tableSize_eq (xs : List Cell) : flatDetLoop.accumulatorSize xs = birdTableSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + (encodedCell x + (flatDetLoop.accumulatorSize xs + 0)) =
      1 + birdCellSize x + birdTableSize xs
    rw [cellSize_eq, ih]
    omega

private theorem determinantLayout : BirdFoldModel flatDetLoop := by
  refine ⟨fun _ => rfl, fun _ _ _ => rfl, tableSize_eq, ?_, flatDetLoop_arg2_bits_le, ?_⟩
  · intro input
    change birdPositionSize input.1 ≤ encodedPositions input.1 + (_ + (_ + (_ + (_ + 0))))
    rw [positionSize_eq]
    omega
  · intro input
    change birdTableSize input.2.2.2.1 ≤
      encodedPositions input.1 + ((1 + natBits input.2.1) +
        (flatDetLoop.accumulatorSize input.2.2.1 + (flatDetLoop.accumulatorSize input.2.2.2.1 + (_ + 0))))
    rw [tableSize_eq, tableSize_eq]
    omega

private theorem determinantCapacity : SourceFold.Budget flatDetLoop_fold flatDetLoop
    (birdFoldInvariant flatDetLoop) ⟨8,3⟩ :=
  birdFoldCapacity flatDetLoop flatDetLoop_fold determinantLayout

ptime_source_fold_bound flatDeterminant using determinantCapacity
ptime_compile_compact flatDeterminant as certifiedFlatDeterminant

end TFNP.LinearSystem
