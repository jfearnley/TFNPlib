import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ClippedTrace
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AffineDigits
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BooleanEmbedding
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleProgram

/-!
# Gate lists for decoding a parity address and evaluating its mesa

The input to each address decoder is shifted and capped inside its
last address cell. The Boolean circuit returns three coefficients
per affine piece. Each signed dyadic coefficient is multiplied by
its coordinate before the five plane values are combined.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open LinearFixpoint StaircaseSmoothing

structure ClippedBlock where
  gates : List AffineGate
  next : Nat
  output : Nat

def constantGate (q : Rational) : AffineGate :=
  ⟨0,0,Rational.zero,Rational.zero,q⟩

def scaleGate (input : Nat) (a b : Rational) : AffineGate :=
  ⟨input,0,a,Rational.zero,b⟩

def probeInputGates (input base count : Nat) (parity : Bool) (probe : Nat) : List AffineGate :=
  let span : Rational := ⟨(2*count-1 : Nat),2*count⟩
  let cap : Rational := ⟨(32*count-1 : Nat),32*count⟩
  let shift : Rational := ⟨32*(if parity then 0 else 1)+(probe+1),64*count⟩
  [scaleGate input span.negate (cap.subRaw shift),scaleGate base ⟨-1,1⟩ cap]

def probeAddressGates (input base count : Nat) (parity : Bool) (probe : Nat) (width : List Unit) :
    List AffineGate :=
  let magnitude : Int := 4096*(count : Int)
  let slope : Rational := ⟨magnitude,1⟩
  let bias : Rational := ⟨-magnitude,2⟩
  probeInputGates input base count parity probe ++ addressGates slope bias width (base+1) (base+2)

def probeAddressWires (width : List Unit) (base : Nat) : List Nat :=
  addressWires width (base+2)

def coefficientBlock (operand : Nat) (coordinate : Option Nat) (wires : List Nat) (base : Nat) : ClippedBlock :=
  let digits := dyadicGates operand wires base (base+1)
  let output := base+1+digits.length
  let finish := match coordinate with
    | some j => ⟨output-1,j,⟨1,1⟩,⟨-1,8⟩,⟨1,4⟩⟩
    | none => scaleGate (output-1) Rational.one ⟨1,8⟩
  ⟨constantGate ⟨1,4⟩ :: digits ++ [finish],output+1,output⟩

def planeBlock (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat) : ClippedBlock :=
  let fixed := coefficientBlock operands.1 none (wires.take width).reverse base
  let alongX := coefficientBlock operands.2.1 (some 0) ((wires.drop width).take width).reverse fixed.next
  let alongY := coefficientBlock operands.2.2 (some 1) ((wires.drop (2*width)).take width).reverse alongX.next
  let add := fun a b => AffineGate.mk a b Rational.one Rational.one ⟨-1,2⟩
  ⟨fixed.gates ++ alongX.gates ++ alongY.gates ++ [add fixed.output alongX.output,add alongY.next alongY.output],
    alongY.next+2,alongY.next+1⟩

def minBlock (base : Nat) (first : Nat) : List Nat → ClippedBlock
  | [] => ⟨[],base,first⟩
  | second :: rest =>
    let more := minBlock (base+2) (base+1) rest
    ⟨minimumGates first second base ++ more.gates,more.next,more.output⟩

def maxBlock (base : Nat) (first : Nat) : List Nat → ClippedBlock
  | [] => ⟨[],base,first⟩
  | second :: rest =>
    let more := maxBlock (base+2) (base+1) rest
    ⟨maximumGates first second base ++ more.gates,more.next,more.output⟩

def planeBank (base : Nat) (operands : Nat × Nat × Nat) (width : Nat) (wires : List Nat) :
    List AffineGate × Nat × List Nat :=
  (List.range 5).foldl (fun state field =>
    let block := planeBlock state.2.1 operands width (wires.drop (3*width*field))
    (state.1 ++ block.gates,block.next,state.2.2 ++ [block.output])) ([],base,[])

def evaluateMesaBlock (oracle : MesaOracle) (base : Nat) (operands : Nat × Nat × Nat) (wires : List Nat) :
    ClippedBlock :=
  let planes := planeBank base operands oracle.coefficientWidth.length wires
  let choose := minBlock planes.2.1 (planes.2.2.headD 0) (planes.2.2.drop 1)
  let capacity := powerFor (2,oracle.coefficientWidth)
  let gain : Rational := ⟨4*(capacity : Int),oracle.scale.precision⟩
  let bias : Rational := ⟨-2*(capacity : Int),oracle.scale.precision⟩
  let clamp := scaleGate choose.output gain bias
  let buffered := scaleGate choose.next ⟨1,2⟩ ⟨1,4⟩
  ⟨planes.1 ++ choose.gates ++ [clamp,buffered],choose.next+2,choose.next+1⟩

end TFNP.QuadraticKKT.Backpropagation
