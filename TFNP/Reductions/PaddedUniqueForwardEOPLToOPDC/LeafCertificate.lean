import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.FoldedDirections
/-! # A bounded accumulator certificate for the bisection leaf -/

namespace TFNP.PaddedLineBisection

open PaddedUniqueForwardEOPL (Instance)
open PTime Encoding SourceMeasurement

abbrev LeafInput := Instance × Interval × List Bits

def runLeaf (input : LeafInput) : Bits := foldLeaf input.1 input.2.1 input.2.2

ptime_encoding leafInputEncoding : LeafInput

set_option maxRecDepth 10000
set_option maxHeartbeats 0
ptime_source_fold_profile runLeaf at boundedChild as leafModel

private abbrev unitSize (xs : List Unit) := (runLeaf_graph.sourceFold.type3.value xs).size
private abbrev bitsSize (xs : Bits) := (runLeaf_graph.sourceFold.type9.value xs).size
private abbrev natListSize (xs : List Nat) := (runLeaf_graph.sourceFold.type6.value xs).size
private abbrev circuitSize (c : BooleanCircuit) := (runLeaf_graph.sourceFold.type2.value c).size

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

private theorem accSize (state : Interval) : leafModel.accumulatorSize state =
    4 + 2 * state.first.length + natBits state.low + natBits state.span := by
  rcases state with ⟨first, low, span⟩
  change 1 + (bitsSize first + ((1 + natBits low) + ((1 + natBits span) + 0))) =
    4 + 2 * first.length + natBits low + natBits span
  rw [bitsSize_eq]
  omega

private theorem circuitWidths (c : BooleanCircuit) : c.inputs.length ≤ circuitSize c ∧ c.outputs.length ≤ circuitSize c := by
  rcases c with ⟨ins, gates, outs⟩
  have hu := units ins
  have hn := naturals outs
  change ins.length ≤ 1 + (unitSize ins + ((runLeaf_graph.sourceFold.type4.value gates).size + (natListSize outs + 0))) ∧
    outs.length ≤ 1 + (unitSize ins + ((runLeaf_graph.sourceFold.type4.value gates).size + (natListSize outs + 0)))
  omega

private theorem inputCapacity (input : leafModel_state) :
    input.1.successor.inputs.length ≤ leafModel.inputSize input ∧ input.1.potential.outputs.length ≤ leafModel.inputSize input ∧
    leafModel.accumulatorSize input.2.1 ≤ leafModel.inputSize input := by
  rcases input with ⟨⟨succ, pot, act⟩, interval, guesses⟩
  have h1 := (circuitWidths succ).1
  have h2 := (circuitWidths pot).2
  let flow := circuitSize succ + (circuitSize pot + (circuitSize act + 0))
  let total := 1 + flow + (leafModel.accumulatorSize interval + ((runLeaf_graph.sourceFold.type10.value guesses).size + 0))
  change succ.inputs.length ≤ total ∧ pot.outputs.length ≤ total ∧ leafModel.accumulatorSize interval ≤ total
  dsimp only [total, flow]
  omega

private def leafInvariant (input state : leafModel_state) : Prop :=
  state.1 = input.1 ∧ state.2.1.first.length ≤ leafModel.inputSize input ∧
    natBits state.2.1.low ≤ leafModel.inputSize input ∧ natBits state.2.1.span ≤ leafModel.inputSize input

private theorem leafCapacity : SourceFold.Budget leafModel_fold leafModel leafInvariant ⟨4, 1⟩ where
  initial input := by
    have acc := (inputCapacity input).2.2
    rw [accSize] at acc
    exact ⟨rfl, by omega, by omega, by omega⟩
  preserves input state head tail invariant _ := by
    obtain ⟨same, _, _, _⟩ := invariant
    obtain ⟨first, low, span⟩ := childWidths state.1 state.2.1 head
    have bounds := inputCapacity input
    change state.1 = input.1 ∧ (boundedChild state.1 state.2.1 head).first.length ≤ leafModel.inputSize input ∧
      natBits (boundedChild state.1 state.2.1 head).low ≤ leafModel.inputSize input ∧
      natBits (boundedChild state.1 state.2.1 head).span ≤ leafModel.inputSize input
    refine ⟨same, ?_⟩
    rw [same] at first low span ⊢
    exact ⟨first.trans bounds.1, low.trans bounds.2.1, span.trans bounds.2.1⟩
  fits input state invariant := by
    obtain ⟨_, first, low, span⟩ := invariant
    change leafModel.accumulatorSize state.2.1 ≤ 4 * (leafModel.inputSize input + 1)^1
    rw [accSize, pow_one]
    omega

ptime_source_fold_bound runLeaf using leafCapacity
ptime_compile runLeaf

end TFNP.PaddedLineBisection
