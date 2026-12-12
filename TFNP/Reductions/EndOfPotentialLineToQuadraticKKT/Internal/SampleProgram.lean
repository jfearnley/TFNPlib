import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseSampleProgram
import TFNP.Data.RationalArithmetic

/-!
# Evaluate a smoothed staircase sample with integer arithmetic

The box endpoints are integer numerators with a common denominator.
Each axis meets at most two cells. Compute the four height
interpolations and their derivatives at the cell midpoints, then
sum their contributions using common denominators.
-/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision PTime.Encoding

structure ScaledSlice where
  cell : Nat
  lo : Nat
  hi : Nat
  deriving BinaryEncoding

def scaledSlices (den lo hi : Nat) : List ScaledSlice :=
  let i := lo/den
  let seam := (i+1)*den
  if hi ≤ seam then [⟨i,lo,hi⟩] else [⟨i,lo,seam⟩,⟨i+1,seam,hi⟩]

def sampleHeight (source : EndOfPotentialLine.Instance) (side i j : Nat) : Int :=
  let high := (queryColor (source,((i : Int),(j : Int))))[0]?.getD false
  if high then 2*(side : Int)+2+(i : Int)+(j : Int) else 2*(side : Int)-(i : Int)-(j : Int)

structure BoxSample where
  height : Rational
  dx : Rational
  dy : Rational
  deriving BinaryEncoding

structure ScaledBox where
  side : Nat
  den : Nat
  xLo : Nat
  xHi : Nat
  yLo : Nat
  yHi : Nat
  deriving BinaryEncoding

def rectangleTerms (source : EndOfPotentialLine.Instance) (side den : Nat)
    (x y : ScaledSlice) : Int × Int × Int :=
  let h00 := sampleHeight source side x.cell y.cell
  let h01 := sampleHeight source side x.cell (y.cell+1)
  let h10 := sampleHeight source side (x.cell+1) y.cell
  let h11 := sampleHeight source side (x.cell+1) (y.cell+1)
  let width : Int := 2*(den : Int)
  let u : Int := (x.lo : Int)+(x.hi : Int)-width*(x.cell : Int)
  let v : Int := (y.lo : Int)+(y.hi : Int)-width*(y.cell : Int)
  let left := (width-v)*h00+v*h01
  let right := (width-v)*h10+v*h11
  let bottom := (width-u)*h00+u*h10
  let top := (width-u)*h01+u*h11
  let volume := ((x.hi : Int)-(x.lo : Int))*((y.hi : Int)-(y.lo : Int))
  (volume*((width-u)*left+u*right), volume*(right-left), volume*(top-bottom))

def addTerms (a b : Int × Int × Int) : Int × Int × Int :=
  (a.1+b.1,a.2.1+b.2.1,a.2.2+b.2.2)

def sampleBox (input : EndOfPotentialLine.Instance × ScaledBox) : BoxSample :=
  let (source,b) := input
  let xs := scaledSlices b.den b.xLo b.xHi
  let ys := scaledSlices b.den b.yLo b.yHi
  let terms := xs.flatMap fun x => ys.map fun y => rectangleTerms source b.side b.den x y
  let total := terms.foldl addTerms (0,0,0)
  let volume := (b.xHi-b.xLo)*(b.yHi-b.yLo)
  let slopeDen := volume*(2*b.den)
  ⟨⟨total.1,slopeDen*(2*b.den)⟩,⟨total.2.1,slopeDen⟩,⟨total.2.2,slopeDen⟩⟩

end TFNP.QuadraticKKT.StaircaseSmoothing
