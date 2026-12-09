import TFNP.Reductions.EndOfLineToStrongSperner.FoldReadings

/-! # Bound a fold scan by the consumed step and coordinate fields -/

namespace TFNP.PlanarPath

open PTime PTime.SourceMeasurement PTime.Number

private def auxSize (xs : List Nat) : Nat :=
  (readFoldAxis_graph.sourceFold.type2.value xs).size

private def stepsSize (xs : List FoldStep) : Nat :=
  (readFoldAxis_graph.sourceFold.type3.value xs).size

private def readingSize (x : FoldReading) : Nat :=
  (readFoldAxis_graph.sourceFold.type8.value x).size

private def readingsSize (xs : List FoldReading) : Nat :=
  (readFoldAxis_graph.sourceFold.type7.value xs).size

private theorem auxSize_cons (x : Nat) (xs : List Nat) :
    auxSize (x::xs) = 2 + natBits x + auxSize xs := by
  change 1 + ((1 + natBits x) + (auxSize xs + 0)) = _
  omega

private theorem stepsSize_cons (s : FoldStep) (xs : List FoldStep) :
    stepsSize (s::xs) = 4 + natBits s.originalLast + natBits s.chunk + stepsSize xs := by
  rcases s with ⟨orig,chunk⟩
  change 1 + ((1 + ((1 + natBits orig) + ((1 + natBits chunk) + 0))) + (stepsSize xs + 0)) =
    4 + natBits orig + natBits chunk + stepsSize xs
  omega

private theorem readingSize_eq (x y chunk : Nat) :
    readingSize ⟨⟨x,y⟩,chunk⟩ = 5 + natBits x + natBits y + natBits chunk := by
  change 1 + ((1 + ((1 + natBits x) + ((1 + natBits y) + 0))) + ((1 + natBits chunk) + 0)) = _
  omega

private theorem readingsSize_cons (a : FoldReading) (xs : List FoldReading) :
    readingsSize (a::xs) = 1 + readingSize a + readingsSize xs := by
  change 1 + (readingSize a + (readingsSize xs + 0)) = _
  omega

private theorem accumulatorSize_eq (axis : Nat) (aux : List Nat) (marks : List FoldReading) :
    readingModel.accumulatorSize (axis,aux,marks) =
      3 + natBits axis + auxSize aux + readingsSize marks := by
  change 1 + ((1 + natBits axis) + ((1 + (auxSize aux + (readingsSize marks + 0))) + 0)) = _
  omega

private theorem modelInputSize (state : readingModel_state) :
    readingModel.inputSize state = readingModel.accumulatorSize state.1 + stepsSize state.2 := by
  change readingModel.accumulatorSize state.1 + (stepsSize state.2 + 0) = _
  rw [Nat.add_zero]

private noncomputable def readCharge (state : readingModel_state) : Nat :=
  readingModel.accumulatorSize state.1 + 2 * stepsSize state.2

private theorem stepCharge_le (value : FoldReadings) (step : FoldStep) (tail : List FoldStep) :
    readCharge (readFold (value,step),tail) ≤ readCharge (value,step::tail) := by
  rcases value with ⟨axis,aux,marks⟩
  let point : GridPoint := ⟨axis,aux.headD 0⟩
  let next := min step.originalLast (snakeDecode step.chunk point)
  have bits : natBits next ≤ natBits step.originalLast := by
    apply BinaryNat.bitLength_mono
    simp only [BinaryNat.toNat_ofNat]
    exact min_le_left ..
  change readingModel.accumulatorSize (next,aux.tail,⟨point,step.chunk⟩::marks) + 2*stepsSize tail ≤
    readingModel.accumulatorSize (axis,aux,marks) + 2*stepsSize (step::tail)
  rw [accumulatorSize_eq,accumulatorSize_eq,readingsSize_cons,stepsSize_cons]
  have width : readingSize ⟨point,step.chunk⟩ = 5 + natBits axis + natBits (aux.headD 0) + natBits step.chunk :=
    readingSize_eq axis (aux.headD 0) step.chunk
  rw [width]
  cases aux with
  | nil =>
    change 3 + natBits next + auxSize [] + (1 + (5 + natBits axis + natBits 0 + natBits step.chunk) + readingsSize marks) +
      2 * stepsSize tail ≤ _
    have zero : natBits 0 = 0 := by
      simpa [natBits] using BinaryNat.length_le_value (BinaryNat.ofNat 0)
    rw [zero]
    omega
  | cons a rest =>
    change 3 + natBits next + auxSize rest + (1 + (5 + natBits axis + natBits a + natBits step.chunk) + readingsSize marks) +
      2 * stepsSize tail ≤ _
    rw [auxSize_cons]
    omega

private def readingInvariant (original state : readingModel_state) : Prop :=
  readCharge state ≤ 2 * readingModel.inputSize original

theorem readingBudget : SourceFold.Budget readingModel_fold readingModel readingInvariant ⟨2,1⟩ where
  initial state := by
    unfold readingInvariant readCharge
    have measured := modelInputSize state
    omega
  preserves original state head tail h remaining := by
    rcases state with ⟨acc,items⟩
    change items = head::tail at remaining
    subst items
    exact (stepCharge_le acc head tail).trans h
  fits original state bounded := by
    unfold readingInvariant readCharge at bounded
    change readingModel.accumulatorSize state.1 ≤ 2 * (readingModel.inputSize original+1)^1
    rw [pow_one]
    omega

ptime_source_fold_bound readFoldAxis using readingBudget

end TFNP.PlanarPath
