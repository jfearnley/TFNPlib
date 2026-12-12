import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.SampleProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseBinarySide
import TFNP.Data.GridCoordinates

/-!
# Compute dyadic affine pieces from an address

The address encodes one point of a parity subgrid. Sample the
normalized smoothed staircase there, round its height and half
gradient, then form the five mesa planes. Their three coefficients
per plane have fixed-width dyadic encodings.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision LinearFixpoint PTime.Encoding

structure MesaOracle where
  source : EndOfPotentialLine.Instance
  addressWidth : List Unit
  xOdd : Bool
  yOdd : Bool
  deriving BinaryEncoding

structure MesaScale where
  side : Nat
  radiusDen : Nat
  heightDen : Nat
  intervals : Nat
  precision : Nat
  deriving BinaryEncoding

def MesaOracle.coefficientWidth (o : MesaOracle) : List Unit :=
  (o.addressWidth ++ o.addressWidth ++ List.replicate 16 ()) ++ o.addressWidth ++ List.replicate 8 ()

def MesaOracle.centerOffset (o : MesaOracle) : Nat :=
  powerFor (2, o.coefficientWidth.drop 1)

def smoothingRadiusDen (side : Nat) : Nat := 128*(4*side+3)

def smoothingHeightDen (side : Nat) : Nat :=
  let r := smoothingRadiusDen side
  let square := (side+1)*(side+1)
  1024*square*square*(4*side+2)*r*r

/-- A linear-length clock with enough bits for the normalized mesh. -/
def mesaAddressWidth (source : EndOfPotentialLine.Instance) : List Unit :=
  let axes := source.line.successor.inputs ++ source.potential.outputs.map (fun _ => ())
  let twice := axes ++ axes
  let four := twice ++ twice
  four ++ twice ++ axes ++ List.replicate 90 ()

def MesaOracle.scale (o : MesaOracle) : MesaScale :=
  let side := staircaseBinarySide o.source
  let r := smoothingRadiusDen side
  let h := smoothingHeightDen side
  let n := 2*powerFor (2,o.addressWidth)-1
  let w := powerFor (2,o.addressWidth ++ o.addressWidth ++ List.replicate 16 ())
  ⟨side,r,h,n,w⟩

def MesaOracle.axes (o : MesaOracle) : List Unit := o.addressWidth ++ o.addressWidth

def MesaOracle.outputs (o : MesaOracle) : List Unit :=
  (List.replicate 15 ()).flatMap fun _ => o.coefficientWidth

def MesaOracle.gridAddress (o : MesaOracle) (w : Bits) : Nat × Nat :=
  let x := LocalOpt.unsigned (w.take o.addressWidth.length)
  let y := LocalOpt.unsigned (w.drop o.addressWidth.length)
  (2*x+(if o.xOdd then 1 else 0),2*y+(if o.yOdd then 1 else 0))

def MesaScale.sampleBounds (s : MesaScale) (x y : Nat) : ScaledBox :=
  let width := s.side*s.radiusDen-2
  ⟨s.side,s.radiusDen*s.intervals,width*x,width*x+2*s.intervals,width*y,width*y+2*s.intervals⟩

def roundScaled (precision : Nat) (q : Rational) : Int :=
  ((precision : Int)*q.numerator)/(q.denominator : Int)

def MesaScale.sampleGradient (s : MesaScale) (q : Rational) : Rational :=
  let stretch := s.side*s.radiusDen-2
  ⟨(stretch : Int)*q.numerator,2*s.radiusDen*s.heightDen*q.denominator⟩

def MesaScale.sampleHeight (s : MesaScale) (q : Rational) : Rational :=
  ⟨(s.heightDen : Int)*(q.denominator : Int)+2*q.numerator,2*s.heightDen*q.denominator⟩

def MesaScale.centerPlane (s : MesaScale) (sample : BoxSample) (x y : Nat) : Int × Int × Int :=
  let gx := roundScaled s.precision (s.sampleGradient sample.dx)
  let gy := roundScaled s.precision (s.sampleGradient sample.dy)
  let offset : Rational := ⟨gx*(x : Int)+gy*(y : Int),s.intervals⟩
  let h := (s.sampleHeight sample.height).mulRaw ⟨s.precision,1⟩
  let base := roundScaled 1 (h.subRaw offset)
  (base,gx,gy)

def MesaScale.planes (s : MesaScale) (center : Int × Int × Int) (x y : Nat) : List Int :=
  let (a,gx,gy) := center
  let wall := (12*s.intervals*s.precision : Nat)
  let p := (s.precision : Int)
  [a,gx,gy,
   a+(6+12*(x : Int))*p,gx-(wall : Int),gy,
   a+(6-12*(x : Int))*p,gx+(wall : Int),gy,
   a+(6+12*(y : Int))*p,gx,gy-(wall : Int),
   a+(6-12*(y : Int))*p,gx,gy+(wall : Int)]

def MesaOracle.numerators (input : MesaOracle × Bits) : List Int :=
  let (o,w) := input
  let s := o.scale
  let (x,y) := o.gridAddress w
  let sample := sampleBox (o.source,s.sampleBounds x y)
  s.planes (s.centerPlane sample x y) x y

def evaluateMesaOracle (input : MesaOracle × Bits) : Bits :=
  let o := input.1
  let bias := o.centerOffset
  let nums := MesaOracle.numerators input
  GridCoordinates.encode o.coefficientWidth (nums.map fun a => (a+(bias : Int)).toNat)

theorem evaluateMesaOracle_length (input : MesaOracle × Bits) :
    (evaluateMesaOracle input).length = input.1.outputs.length := by
  rw [evaluateMesaOracle,GridCoordinates.encode_length]
  simp [MesaOracle.outputs,MesaOracle.numerators,MesaScale.planes]
  omega

end TFNP.QuadraticKKT.StaircaseSmoothing
