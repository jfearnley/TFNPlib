import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.LeafCertificate

/-! # Certifying the two bisection passes independently -/

namespace TFNP.PaddedLineBisection

open PTime Encoding SourceMeasurement
open PaddedUniqueForwardEOPL (Instance)

abbrev TargetSeed := Bits × LeafInput
abbrev TargetInput := LeafData × LeafInput

def prepareTargets (input : TargetSeed) : TargetInput := (prepareLeafData (input.2.1, input.1), input.2)
def runTargets (input : TargetInput) : List Bits := foldCachedTargets input.2.1 input.1 input.2.2.1 input.2.2.2

set_option maxRecDepth 10000
set_option maxHeartbeats 0

ptime_encoding targetSeedEncoding : TargetSeed
ptime_encoding targetInputEncoding : TargetInput
ptime_encoding targetListEncoding : List Bits
ptime_compile prepareTargets as bisectionPrepareTargets

ptime_source_fold_profile runTargets at addCachedTarget as targetModel

private abbrev unitSize (xs : List Unit) := (runTargets_graph.sourceFold.type6.value xs).size
private abbrev bitsSize (xs : Bits) := (runTargets_graph.sourceFold.type2.value xs).size
private abbrev natListSize (xs : List Nat) := (runTargets_graph.sourceFold.type9.value xs).size
private abbrev circuitSize (c : BooleanCircuit) := (runTargets_graph.sourceFold.type5.value c).size
private abbrev intervalSize (v : Interval) := (runTargets_graph.sourceFold.type11.value v).size
private abbrev blocksSize (xs : List Bits) := (runTargets_graph.sourceFold.type12.value xs).size

private theorem units (xs : List Unit) : xs.length ≤ unitSize xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons a rest ih =>
    change rest.length + 1 ≤ 1 + (1 + (unitSize rest + 0))
    omega

private theorem bitsSize_eq (xs : Bits) : bitsSize xs = 2 * xs.length + 1 := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    change 1 + (1 + (bitsSize rest + 0)) = 2 * (rest.length + 1) + 1
    omega

private theorem naturals (xs : List Nat) : xs.length ≤ natListSize xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons n rest ih =>
    change rest.length + 1 ≤ 1 + ((1 + natBits n) + (natListSize rest + 0))
    omega

private theorem circuitWidths (c : BooleanCircuit) : c.inputs.length ≤ circuitSize c ∧ c.outputs.length ≤ circuitSize c := by
  rcases c with ⟨ins, gates, outs⟩
  have hu := units ins
  have hn := naturals outs
  let measured := 1 + (unitSize ins + ((runTargets_graph.sourceFold.type7.value gates).size + (natListSize outs + 0)))
  change ins.length ≤ measured ∧ outs.length ≤ measured
  dsimp only [measured]
  omega

private theorem intervalSize_eq (v : Interval) : intervalSize v =
    4 + 2 * v.first.length + natBits v.low + natBits v.span := by
  rcases v with ⟨first, low, span⟩
  change 1 + (bitsSize first + ((1 + natBits low) + ((1 + natBits span) + 0))) =
    4 + 2 * first.length + natBits low + natBits span
  rw [bitsSize_eq]
  omega

private theorem blocksSize_cons (bits : Bits) (rest : List Bits) :
    blocksSize (bits :: rest) = 2 + 2 * bits.length + blocksSize rest := by
  change 1 + (bitsSize bits + (blocksSize rest + 0)) = _
  rw [bitsSize_eq]
  omega

private theorem accumulatorSize_eq (state : Interval × List Bits) :
    targetModel.accumulatorSize state = 1 + intervalSize state.1 + blocksSize state.2 := by
  rcases state with ⟨v, targets⟩
  change 1 + (intervalSize v + (blocksSize targets + 0)) = 1 + intervalSize v + blocksSize targets
  omega

private theorem inputCapacity (input : targetModel_state) :
    input.1.successor.inputs.length ≤ targetModel.inputSize input ∧
    input.1.potential.outputs.length ≤ targetModel.inputSize input ∧
    intervalSize input.2.2.1.1 ≤ targetModel.inputSize input ∧
    blocksSize input.2.2.1.2 + blocksSize input.2.2.2 ≤ targetModel.inputSize input := by
  rcases input with ⟨⟨succ, pot, act⟩, leaf, ⟨v, targets⟩, guesses⟩
  have h1 := (circuitWidths succ).1
  have h2 := (circuitWidths pot).2
  let flow := 1 + (circuitSize succ + (circuitSize pot + (circuitSize act + 0)))
  let total := flow + ((runTargets_graph.sourceFold.type1.value leaf).size +
    (targetModel.accumulatorSize (v, targets) + (blocksSize guesses + 0)))
  change succ.inputs.length ≤ total ∧ pot.outputs.length ≤ total ∧ intervalSize v ≤ total ∧
    blocksSize targets + blocksSize guesses ≤ total
  simp only [total, flow, accumulatorSize_eq]
  omega

private theorem targetStep_size (x : Instance) (leaf : LeafData) (state : Interval × List Bits) (guess : Bits) :
    blocksSize (addCachedTarget x leaf state guess).2 + 1 = blocksSize state.2 + blocksSize [guess] := by
  simp only [addCachedTarget, blocksSize_cons, fitBlock_length]
  change _ = blocksSize state.2 + (2 + 2 * guess.length + 1)
  omega

private def targetInvariant (input state : targetModel_state) : Prop :=
  let maxSize := targetModel.inputSize input
  let accumulator := state.2.2.1
  state.1 = input.1 ∧ accumulator.1.first.length ≤ maxSize ∧ natBits accumulator.1.low ≤ maxSize ∧
    natBits accumulator.1.span ≤ maxSize ∧ blocksSize accumulator.2 + blocksSize state.2.2.2 ≤ maxSize

private theorem targetCapacity : SourceFold.Budget targetModel_fold targetModel targetInvariant ⟨5, 1⟩ where
  initial input := by
    have capacity := inputCapacity input
    have this := capacity.2.2.1
    rw [intervalSize_eq] at this
    exact ⟨rfl, by omega, by omega, by omega, capacity.2.2.2⟩
  preserves input state head tail invariant remaining := by
    obtain ⟨same, _, _, _, count⟩ := invariant
    let advanced := addCachedTarget state.1 state.2.1 state.2.2.1 head
    have ⟨first, low, span, _, _⟩ := addCachedTarget_widths state.1 state.2.1 state.2.2.1 head
    change state.2.2.2 = head :: tail at remaining
    rw [remaining, blocksSize_cons] at count
    have transfer := targetStep_size state.1 state.2.1 state.2.2.1 head
    rw [blocksSize_cons] at transfer
    change blocksSize advanced.2 + 1 = blocksSize state.2.2.1.2 + (2 + 2 * head.length + 1) at transfer
    have bound := inputCapacity input
    change state.1 = input.1 ∧ advanced.1.first.length ≤ targetModel.inputSize input ∧
      natBits advanced.1.low ≤ targetModel.inputSize input ∧ natBits advanced.1.span ≤ targetModel.inputSize input ∧
        blocksSize advanced.2 + blocksSize tail ≤ targetModel.inputSize input
    refine ⟨same, ?_, ?_, ?_, by omega⟩
    · exact first.trans (same.symm ▸ bound.1)
    · exact low.trans (same.symm ▸ bound.2.1)
    · exact span.trans (same.symm ▸ bound.2.1)
  fits input state invariant := by
    obtain ⟨_, first, low, span, count⟩ := invariant
    change targetModel.accumulatorSize state.2.2.1 ≤ 5 * (targetModel.inputSize input + 1)^1
    rw [accumulatorSize_eq, intervalSize_eq, pow_one]
    omega

ptime_source_fold_bound runTargets using targetCapacity
ptime_compile runTargets

end TFNP.PaddedLineBisection
