import TFNP.Problems.ConsensusHalving.Semantics
import TFNP.Reductions.NDStrongTuckerToConsensusHalving.Rounding

/-! # Placing the input rows and circuit copies on a single interval -/

namespace TFNP.NDStrongTucker

open ConsensusHalving (Block Agent)
open PTime.Encoding

inductive GateInput where
  | sample (row column : Nat)
  | earlierGate (index : Nat)
  deriving Repr, DecidableEq, BinaryEncoding

inductive SimulatedGate where
  | invert (input : GateInput)
  | nand (left right : GateInput)
  deriving Repr, DecidableEq, BinaryEncoding

structure Layout where
  dimensions : Nat
  gates : Nat
  deriving Repr, DecidableEq, BinaryEncoding

def Layout.copies (layout : Layout) : Nat := 3 * layout.dimensions
def Layout.rowLength (layout : Layout) : Nat := 7 * rowResolution layout.dimensions
def Layout.inputLength (layout : Layout) : Nat := layout.dimensions * layout.rowLength * layout.copies
def Layout.length (layout : Layout) : Nat := layout.inputLength + 4 * layout.copies * layout.gates

def Layout.inputPosition (layout : Layout) (copy row column : Nat) : Nat :=
  (row * layout.rowLength + column) * layout.copies + copy

def Layout.gatePosition (layout : Layout) (copy gate : Nat) : Nat :=
  layout.inputLength + 4 * (copy * layout.gates + gate)

def Layout.inputOf (layout : Layout) (copy : Nat) : GateInput → Nat
  | .sample row column => layout.inputPosition copy row column
  | .earlierGate index => layout.gatePosition copy index + 1

/-- A unit interval in the unscaled construction, carrying the specified mass. -/
def Layout.unitBlock (layout : Layout) (position numerator denominator : Nat) : Block :=
  ⟨⟨Int.ofNat position, layout.length⟩, ⟨Int.ofNat (position + 1), layout.length⟩,
    ⟨Int.ofNat (numerator * layout.length), denominator⟩⟩

def Layout.gateAgent (layout : Layout) (copy index : Nat) (gate : SimulatedGate) : Agent :=
  let start := layout.gatePosition copy index
  match gate with
  | .invert input =>
    [layout.unitBlock start 1 3, layout.unitBlock (start + 2) 1 3, layout.unitBlock (layout.inputOf copy input) 1 3]
  | .nand left right =>
    [layout.unitBlock start 1 5, layout.unitBlock (start + 2) 2 5,
      layout.unitBlock (layout.inputOf copy left) 1 5, layout.unitBlock (layout.inputOf copy right) 1 5]

def Layout.auxiliaryAgent (layout : Layout) (copy index : Nat) : Agent :=
  [layout.unitBlock (layout.gatePosition copy index + 3) 1 1]

def Layout.feedbackAgent (layout : Layout) (output : Nat) : Agent :=
  (List.range layout.copies).map fun copy => layout.unitBlock (layout.gatePosition copy output + 1) 1 layout.copies

def constructionAgents (dimensions : Nat) (gates : List SimulatedGate) (outputs : List Nat) : List Agent :=
  let layout : Layout := ⟨dimensions, gates.length⟩
  let regional := (List.range layout.copies).flatMap fun copy =>
    gates.zipIdx.flatMap fun (gate, index) => [layout.gateAgent copy index gate, layout.auxiliaryAgent copy index]
  regional ++ outputs.map layout.feedbackAgent

theorem Layout.inputPosition_lt {layout : Layout} {copy row column : Nat}
    (copyFits : copy < layout.copies) (rowFits : row < layout.dimensions) (columnFits : column < layout.rowLength) :
    layout.inputPosition copy row column < layout.inputLength := by
  have block := Nat.mul_le_mul_right layout.rowLength (Nat.succ_le_of_lt rowFits)
  have ordinal : row * layout.rowLength + column < layout.dimensions * layout.rowLength := by
    rw [Nat.succ_mul] at block
    omega
  have port := Nat.mul_le_mul_right layout.copies (Nat.succ_le_of_lt ordinal)
  rw [Nat.succ_mul] at port
  unfold Layout.inputPosition Layout.inputLength
  omega

theorem Layout.gatePosition_fits {layout : Layout} {copy gate : Nat}
    (copyFits : copy < layout.copies) (gateFits : gate < layout.gates) :
    layout.inputLength ≤ layout.gatePosition copy gate ∧ layout.gatePosition copy gate + 4 ≤ layout.length := by
  refine ⟨Nat.le_add_right .., ?_⟩
  have copyEnd := Nat.mul_le_mul_right layout.gates (Nat.succ_le_of_lt copyFits)
  rw [Nat.succ_mul] at copyEnd
  have ordinal : copy * layout.gates + gate + 1 ≤ layout.copies * layout.gates := by omega
  have scaled := Nat.mul_le_mul_left 4 ordinal
  unfold Layout.gatePosition Layout.length
  rw [Nat.mul_assoc]
  omega

theorem Layout.unitBlock_valid {layout : Layout} {position numerator denominator : Nat}
    (inside : position < layout.length) (positive : 0 < denominator) :
    (layout.unitBlock position numerator denominator).valid = true := by
  have scale : 0 < layout.length := inside.pos
  simp [Layout.unitBlock, Block.valid, ConsensusHalving.inInterval, Rational.le, Rational.one, scale,
    positive, inside.le, inside]
  omega

theorem Layout.unitBlock_mass {layout : Layout} {position numerator denominator : Nat}
    (inside : position < layout.length) (positive : 0 < denominator) :
    ((layout.unitBlock position numerator denominator).valueOn Rational.zero Rational.one).toRat =
      (numerator : Rat) / denominator := by
  let block := layout.unitBlock position numerator denominator
  have valid : block.valid = true := layout.unitBlock_valid inside positive
  have one : Rational.one.toRat = 1 := by decide
  rw [Block.valueOn_toRat block valid (by decide) (by decide) (by rw [Rational.toRat_zero, one]; norm_num),
    Rational.toRat_zero, one]
  have scale : (0 : Rat) < layout.length := by exact_mod_cast inside.pos
  have left : block.left.toRat = (position : Rat) / layout.length := by
    rw [Rational.toRat_eq_div]
    simp [block, Layout.unitBlock]
  have right : block.right.toRat = (position + 1 : Rat) / layout.length := by
    rw [Rational.toRat_eq_div]
    simp [block, Layout.unitBlock]
  have density : block.density.toRat = (numerator : Rat) * layout.length / denominator := by
    rw [Rational.toRat_eq_div]
    simp [block, Layout.unitBlock]
  have leftNonneg : 0 ≤ (position : Rat) / layout.length := by positivity
  have rightBound : (position + 1 : Rat) / layout.length ≤ 1 := by
    rw [div_le_iff₀ scale, one_mul]
    exact_mod_cast (Nat.succ_le_of_lt inside)
  have ordered : (position : Rat) / layout.length ≤ (position + 1 : Rat) / layout.length := by
    apply div_le_div_of_nonneg_right _ scale.le
    linarith
  rw [Block.primitive, Block.primitive, left, right, density, min_eq_right rightBound,
    min_eq_left (leftNonneg.trans ordered), max_eq_right (sub_nonneg.mpr ordered),
    max_eq_left (sub_nonpos.mpr leftNonneg), zero_mul, sub_zero, ← sub_div, add_sub_cancel_left]
  field_simp

theorem constructionAgents_count (dimensions : Nat) (gates : List SimulatedGate) (outputs : List Nat) :
    (constructionAgents dimensions gates outputs).length = 6 * dimensions * gates.length + outputs.length := by
  have length (copy : Nat) :
      (gates.zipIdx.flatMap fun (gate, index) =>
        [Layout.gateAgent ⟨dimensions, gates.length⟩ copy index gate,
          Layout.auxiliaryAgent ⟨dimensions, gates.length⟩ copy index]).length = 2 * gates.length := by
    simp [List.length_flatMap, List.map_const', List.sum_replicate]
    omega
  simp [constructionAgents, List.length_flatMap, length, List.map_const', List.sum_replicate, Layout.copies]
  ring

end TFNP.NDStrongTucker
