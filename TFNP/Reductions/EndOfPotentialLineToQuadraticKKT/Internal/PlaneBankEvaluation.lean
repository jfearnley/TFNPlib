import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BlockSchedule
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PlaneEvaluation

/-! # Evaluate the five scheduled affine planes -/

namespace TFNP.QuadraticKKT.Backpropagation

open StaircaseSmoothing BooleanArithmetic

private theorem coefficientBlock_length (operand : Nat) (coordinate : Option Nat) (wires : List Nat) (base : Nat) :
    (coefficientBlock operand coordinate wires base).gates.length = 2+3*wires.length := by
  simp only [coefficientBlock,List.length_cons,List.length_append,List.length_nil,dyadicGates_length]
  omega

def planeGateCount (width : Nat) : Nat := 8+9*width

theorem planeBlock_gateCount (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (fits : 3*width ≤ wires.length) :
    (planeBlock base operands width wires).gates.length = planeGateCount width := by
  have fit1 : width ≤ wires.length := by omega
  have fit2 : width ≤ wires.length-width := by omega
  have fit3 : width ≤ wires.length-2*width := by omega
  simp only [planeBlock,List.length_append,List.length_cons,List.length_nil,coefficientBlock_length,
    List.length_reverse,List.length_take,List.length_drop,min_eq_left fit1,min_eq_left fit2,min_eq_left fit3,
    planeGateCount]
  omega

theorem planeBlock_nextAt (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (fits : 3*width ≤ wires.length) :
    (planeBlock base operands width wires).next = base+planeGateCount width := by
  have fit1 : width ≤ wires.length := by omega
  have fit2 : width ≤ wires.length-width := by omega
  have fit3 : width ≤ wires.length-2*width := by omega
  simp only [planeBlock,coefficientBlock_next,coefficientBlock_length,List.length_reverse,List.length_take,
    List.length_drop,min_eq_left fit1,min_eq_left fit2,min_eq_left fit3,planeGateCount]
  omega

theorem planeBlock_outputAt (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (fits : 3*width ≤ wires.length) :
    (planeBlock base operands width wires).output = base+planeGateCount width-1 := by
  have next := planeBlock_nextAt base operands width wires fits
  dsimp only [planeBlock] at next ⊢
  omega

def planeBankBlock (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (base field : Nat) : ClippedBlock :=
  planeBlock (base+field*planeGateCount width) operands width (wires.drop (3*width*field))

private theorem planeBank_width_room (wires : List Nat) (width field : Nat)
    (length : 15*width ≤ wires.length) (fit : field < 5) :
    3*width ≤ (wires.drop (3*width*field)).length := by
  have h : 3*width*field ≤ 3*width*4 := Nat.mul_le_mul_left _ (by omega)
  rw [List.length_drop]
  omega

private theorem planeBank_layout (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (length : 15*width ≤ wires.length) :
    let build := fun field start => planeBlock start operands width (wires.drop (3*width*field))
    (scheduleBlocks build (List.range 5) base).1 =
      (List.range 5).map (fun field => ⟨field,base+field*planeGateCount width,planeBankBlock operands width wires base field⟩) := by
  let build := fun field start => planeBlock start operands width (wires.drop (3*width*field))
  have next (field : Nat) (mem : field ∈ List.range 5) (start : Nat) :
      (build field start).next = start+planeGateCount width :=
    planeBlock_nextAt start operands width _ (planeBank_width_room wires width field length (List.mem_range.mp mem))
  change (scheduleBlocks build (List.range 5) base).1 = _
  rw [scheduleBlocks_uniform build _ base (planeGateCount width) next]
  rfl

theorem planeBank_inputs (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (length : 15*width ≤ wires.length) :
    (planeBank base operands width wires).2.2 =
      (List.range 5).map (fun field => (planeBankBlock operands width wires base field).output) := by
  let build := fun field start => planeBlock start operands width (wires.drop (3*width*field))
  have fold := scheduleBlocks_fold build (List.range 5) ([],base,[])
  have layout := planeBank_layout base operands width wires length
  change planeBank base operands width wires = _ at fold
  rw [fold,layout]
  simp only [List.nil_append,List.map_map]
  rfl

theorem planeBank_end (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (axisEarlier : 1 < base)
    (operandsEarlier : operands.1 < base ∧ operands.2.1 < base ∧ operands.2.2 < base)
    (wiresEarlier : ∀ w ∈ wires, w < base) :
    (planeBank base operands width wires).2.1 = base+(planeBank base operands width wires).1.length := by
  let build := fun field start => planeBlock start operands width (wires.drop (3*width*field))
  exact (foldBlocks_ready build (List.range 5) base ([],base,[]) trivial (by simp) (by simp)
    (fun field _ start le => planeBlock_ready start operands width (wires.drop (3*width*field))
      ⟨operandsEarlier.1.trans_le le,operandsEarlier.2.1.trans_le le,operandsEarlier.2.2.trans_le le⟩
      (axisEarlier.trans_le le) (fun w mem => (wiresEarlier w (List.mem_of_mem_drop mem)).trans_le le))).2.1

theorem planeBank_gateEquations (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat)
    (v offset : Nat → Rat) (axisEarlier : 1 < base)
    (operandsEarlier : operands.1 < base ∧ operands.2.1 < base ∧ operands.2.2 < base)
    (wiresEarlier : ∀ w ∈ wires, w < base) (length : 15*width ≤ wires.length)
    (steps : GateEquations v offset base (planeBank base operands width wires).1) :
    ∀ field < 5, GateEquations v offset (base+field*planeGateCount width)
      (planeBankBlock operands width wires base field).gates := by
  let build := fun field start => planeBlock start operands width (wires.drop (3*width*field))
  have fold := scheduleBlocks_fold build (List.range 5) ([],base,[])
  change planeBank base operands width wires = _ at fold
  rw [fold] at steps
  have equations := scheduleBlocks_equations build (List.range 5) base v offset
    (fun field _ start le => planeBlock_ready start operands width (wires.drop (3*width*field))
      ⟨operandsEarlier.1.trans_le le,operandsEarlier.2.1.trans_le le,operandsEarlier.2.2.trans_le le⟩
      (axisEarlier.trans_le le) (fun w mem => (wiresEarlier w (List.mem_of_mem_drop mem)).trans_le le)) steps
  rw [planeBank_layout base operands width wires length] at equations
  intro field fit
  exact equations _ (List.mem_map.mpr ⟨field,List.mem_range.mpr fit,rfl⟩)

def planeWords (bits : Bits) (width field : Nat) : Bits × Bits × Bits :=
  let slice := bits.drop (3*width*field)
  ((slice.take width).reverse,((slice.drop width).take width).reverse,((slice.drop (2*width)).take width).reverse)

theorem planeBank_evaluated (v offset : Nat → Rat) (base : Nat) (operands : Nat × Nat × Nat)
    (width : Nat) (wires : List Nat) (bits : Bits) (rails : Rat × Rat × Rat) (noise : Rat)
    (axisEarlier : 1 < base) (operandsEarlier : operands.1 < base ∧ operands.2.1 < base ∧ operands.2.2 < base)
    (wiresEarlier : ∀ w ∈ wires, w < base) (length : 15*width ≤ wires.length)
    (xBox : 0 ≤ v 0 ∧ v 0 ≤ 1) (yBox : 0 ≤ v 1 ∧ v 1 ≤ 1)
    (railValues : v operands.1 = 1/2+rails.1 ∧ v operands.2.1 = 1/4+v 0/4+rails.2.1 ∧
      v operands.2.2 = 1/4+v 1/4+rails.2.2)
    (railBounds : |rails.1| ≤ noise ∧ |rails.2.1| ≤ noise ∧ |rails.2.2| ≤ noise)
    (bitEq : wires.map v = bits.map bit)
    (signed : ∀ field < 5,
      let words := planeWords bits width field
      |coefficientFraction words.1-1/2| ≤ 1/8 ∧
        |coefficientFraction words.2.1-1/2| ≤ 1/8 ∧ |coefficientFraction words.2.2-1/2| ≤ 1/8)
    (bounded : ∀ j, |offset j| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset base (planeBank base operands width wires).1) :
    ((planeBank base operands width wires).2.2).map v =
      (List.range 5).map (fun field => planeValue (v 0) (v 1) (planeWords bits width field)+
        planeError offset rails (planeWords bits width field) (base+field*planeGateCount width)) := by
  have eq := planeBank_gateEquations base operands width wires v offset axisEarlier operandsEarlier wiresEarlier length steps
  rw [planeBank_inputs base operands width wires length,List.map_map]
  apply List.map_congr_left
  intro field mem
  have fit := List.mem_range.mp mem
  let slice := wires.drop (3*width*field)
  let digits := planeWords bits width field
  have mapped : ∀ skip, (((slice.drop skip).take width).reverse).map v =
      ((((bits.drop (3*width*field)).drop skip).take width).reverse).map bit := by
    intro skip
    have h := congrArg (fun xs : List Rat => (((xs.drop (3*width*field)).drop skip).take width).reverse) bitEq
    simpa only [slice,List.map_reverse,List.map_take,List.map_drop] using h
  have localBits : (slice.take width).reverse.map v = digits.1.map bit ∧
      ((slice.drop width).take width).reverse.map v = digits.2.1.map bit ∧
      ((slice.drop (2*width)).take width).reverse.map v = digits.2.2.map bit :=
    ⟨by simpa only [List.drop_zero,digits,planeWords] using mapped 0,mapped width,mapped (2*width)⟩
  exact planeBlock_evaluated v offset (base+field*planeGateCount width) operands width slice digits rails noise
    xBox yBox railValues railBounds localBits (signed field fit) bounded small (eq field fit)

end TFNP.QuadraticKKT.Backpropagation
