import TFNP.Data.BinaryMagnitude
import TFNP.Data.Circuit.NandCompilation
import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.PackedBits

/-!
# Implement the sampled displacement map with eight registers

Registers 0 and 1 hold the current sample coordinates. Registers 2 and
3 accumulate the displacements around an offset from zero. Register 4
packs the Boolean inputs and evaluated wires. Registers 5, 6 and 7
are scratch space for extracting and evaluating bits.
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram

open BooleanCircuit RegisterProgram PackedBits LinearFixpoint

def one : Rational := ⟨1, 1⟩
def half : Rational := ⟨1, 2⟩
def quarter : Rational := ⟨1, 4⟩
def weight : Rational := ⟨1, 128⟩

def appendBit (ticks : List Unit) (scratch : Nat) : Program :=
  [⟨scratch, .scale ⟨1, powerFor (4, () :: ticks)⟩ scratch⟩, ⟨4, .add 4 scratch⟩]

def readWire (inputs : Nat) (ticks : List Unit) (d : Scratch) (w : Wire) : Program :=
  let i := match w with
    | .input port => if port < inputs then port else ticks.length
    | .gate i => inputs + i
  if i < ticks.length then
    fetch d (ticks.take i)
  else [⟨d.index, .constant Rational.zero⟩]

/-- A NAND is the complement of the saturated sum of the complements. -/
def evaluateGate (input : Nat × List Unit × NandGate) : Program :=
  let (width, ticks, gate) := input
  match gate with
  | .invert wire =>
    readWire width ticks .first wire ++
      [⟨7, .constant one⟩, ⟨6, .sub 7 6⟩] ++ appendBit ticks 6
  | .nand a b =>
    readWire width ticks .first a ++ readWire width ticks .second b ++
      [⟨5, .constant one⟩, ⟨6, .sub 5 6⟩, ⟨7, .sub 5 7⟩, ⟨6, .add 6 7⟩] ++ appendBit ticks 6

def evaluateGates (inputCount : Nat) (clock : List Unit) : List NandGate → Program
  | [] => []
  | gate :: gates =>
    evaluateGate (inputCount, clock, gate) ++ evaluateGates inputCount (() :: clock) gates

def evaluateNet (c : NandNetlist) : Program :=
  evaluateGates c.inputs.length c.inputs c.gates

/-- A sample digit uses a linear ramp just below the half-way point. The
ramp has width `1 / amplify`. Multiplication is after removing half the
leading digit, so it preserves the remainder at well-positioned points. -/
def takeDigit (input : Nat × List Unit) : Program :=
  let (amplify, place) := input
  [⟨7, .constant ⟨Int.ofNat (amplify / 2 - 1), amplify⟩⟩,
   ⟨6, .sub 5 7⟩, ⟨6, .scale ⟨Int.ofNat amplify, 1⟩ 6⟩,
   ⟨7, .scale half 6⟩, ⟨5, .sub 5 7⟩,
   ⟨5, .scale ⟨2, 1⟩ 5⟩] ++ appendBit place 6

def readDigits (amplify : Nat) (seen : List Unit) : List Unit → Program
  | [] => []
  | _ :: rest => takeDigit (amplify, seen) ++ readDigits amplify (() :: seen) rest

def readAxis (input : List Unit × Nat × Nat × List Unit) : Program :=
  let (axis, coord, amplify, seen) := input
  [⟨5, .copy coord⟩] ++ readDigits amplify seen axis

/-- Append both coordinates to the packed word, most-significant digit
first. The input wires of the padded coloring use this order. -/
def readSample (axis : List Unit) (amplify : Nat) : Program :=
  [⟨4, .constant Rational.zero⟩] ++
    readAxis (axis, 0, amplify, []) ++ readAxis (axis, 1, amplify, axis)

def readSignals (c : NandNetlist) : Program :=
  let ticks := c.inputs ++ c.gates.map (fun _ => ())
  readWire c.inputs.length ticks .first (c.outputs[0]?.getD (.input c.inputs.length)) ++
  readWire c.inputs.length ticks .second (c.outputs[1]?.getD (.input c.inputs.length))

def applySignals : Program :=
  [⟨5, .sub 7 6⟩, ⟨5, .scale weight 5⟩, ⟨2, .add 2 5⟩,
   ⟨5, .scale weight 6⟩, ⟨3, .add 3 5⟩,
   ⟨5, .constant one⟩, ⟨5, .sub 5 6⟩, ⟨5, .sub 5 7⟩,
   ⟨5, .scale weight 5⟩, ⟨2, .sub 2 5⟩, ⟨3, .sub 3 5⟩]

def accumulate (c : NandNetlist) : Program := readSignals c ++ applySignals

def nextSample (side : Nat) : Program :=
  [⟨7, .constant ⟨1, 20 * side⟩⟩, ⟨0, .add 0 7⟩, ⟨1, .add 1 7⟩]

def sample (input : List Unit × NandNetlist × Nat) : Program :=
  let (axis, net, side) := input
  nextSample side ++ readSample axis (40 * side) ++ evaluateNet net ++ accumulate net

def prepare (side : Nat) : Program :=
  let contract : Rational := ⟨Int.ofNat (side - 1), side⟩
  [⟨7, .constant quarter⟩,
   ⟨2, .scale half 0⟩, ⟨2, .add 2 7⟩, ⟨3, .scale half 1⟩, ⟨3, .add 3 7⟩,
   ⟨0, .scale contract 0⟩, ⟨1, .scale contract 1⟩]

def finish : Program :=
  [⟨7, .constant quarter⟩,
   ⟨0, .sub 2 7⟩, ⟨0, .scale ⟨2, 1⟩ 0⟩,
   ⟨1, .sub 3 7⟩, ⟨1, .scale ⟨2, 1⟩ 1⟩]

def resetScratch : Program :=
  [⟨2, .constant Rational.zero⟩, ⟨3, .constant Rational.zero⟩,
   ⟨4, .constant Rational.zero⟩, ⟨5, .constant Rational.zero⟩,
   ⟨6, .constant Rational.zero⟩, ⟨7, .constant Rational.zero⟩]

def compile (input : List Unit × NandNetlist) : Program :=
  let (axis, net) := input
  let side := powerFor (2, axis)
  resetScratch ++ prepare side ++ (List.range 9).flatMap (fun _ => sample (axis, net, side)) ++ finish

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.BrouwerProgram
