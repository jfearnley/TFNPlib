import TFNP.Problems.ContinuousLocalOpt
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticBlock
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeMedianBlock
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseBinarySide

/-! # Construct the normalized continuous circuits from the stencil query circuit -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def staircaseInputRails : ProbeArithmeticInputs := ⟨⟨0,1,3,4⟩,13,14,2,6⟩

def staircaseStepDenominator (side : Nat) : Nat := 10*(8*side+5)

def staircaseHeightCap (side : Nat) : Nat := 4*side+2

def staircaseConstants (side : Nat) : List Gate :=
  [.constant Rational.zero,.constant Rational.one,.constant ⟨2,1⟩,.constant ⟨1,32⟩,.constant ⟨32,1⟩,
    .constant ⟨side,1⟩,.constant ⟨2*side,1⟩,.constant ⟨1,side⟩,
    .constant ⟨1,staircaseHeightCap side⟩,.constant ⟨1,staircaseStepDenominator side⟩,
    .input 0,.input 1,.input 2,.mul 5 10,.mul 5 11]

def staircaseProbeBank (cuts : List Nat) (colors : Circuit) : List Gate :=
  (List.range 5).flatMap fun i =>
    probeArithmeticGates staircaseInputRails (15+probeArithmeticWidth cuts.length colors.gates.length*i) i cuts colors

def staircaseProbeOutputs (cuts : List Nat) (colors : Circuit) : List StencilPins :=
  (List.range 5).map fun i =>
    probeArithmeticOutputs (probeArithmeticLayout (15+probeArithmeticWidth cuts.length colors.gates.length*i)
      cuts.length colors.gates.length)

def staircaseBody (side : Nat) (cuts : List Nat) (colors : Circuit) : List Gate :=
  staircaseConstants side ++ staircaseProbeBank cuts colors

def staircasePotentialCircuit (side : Nat) (cuts : List Nat) (colors : Circuit) : Circuit :=
  let body := staircaseBody side cuts colors
  let values := (staircaseProbeOutputs cuts colors).map StencilPins.left
  let median := sortNetwork (body.length,values)
  ⟨[(),(),()],body ++ median.gates ++ [.mul (medianProbePin median) 8,.sub 1 median.next], [median.next+1]⟩

def staircaseUpdateCircuit (side : Nat) (cuts : List Nat) (colors : Circuit) : Circuit :=
  let body := staircaseBody side cuts colors
  let values := staircaseProbeOutputs cuts colors
  let medianX := sortNetwork (body.length,values.map StencilPins.center)
  let medianY := sortNetwork (medianX.next,values.map StencilPins.right)
  let out := medianY.next
  ⟨[(),(),()],body ++ medianX.gates ++ medianY.gates ++
    [.mul (medianProbePin medianX) 9,.add 13 out,.mul 7 (out+1),
      .mul (medianProbePin medianY) 9,.add 14 (out+3),.mul 7 (out+4)], [out+2,out+5,12]⟩

def staircaseProbeCutsFor (width : List Unit) : List Nat :=
  (width.foldl (fun (power,cuts) _ => (2*power,power::cuts)) (1,[])).2

theorem staircaseProbeCutsFor_eq (width : List Unit) : staircaseProbeCutsFor width = probeCuts width.length := by
  let advance := fun (pair : Nat × List Nat) (_ : Unit) => (2*pair.1,pair.1::pair.2)
  have values : width.foldl advance (1,[]) = (2^width.length,probeCuts width.length) := by
    induction width using List.reverseRecOn with
    | nil => rfl
    | append_singleton rest head ih =>
      rw [List.foldl_append,ih]
      simp only [List.foldl_cons,List.foldl_nil,advance,List.length_append,List.length_cons,List.length_nil,probeCuts,
        Nat.pow_succ]
      rw [Nat.mul_comm 2]
  exact congrArg Prod.snd values

def staircaseCircuitWidths (x : EndOfPotentialLine.Instance) : List Unit :=
  x.line.successor.inputs ++ x.potential.outputs.map (fun _ => ()) ++ [(),(),(),(),(),(),()]

theorem staircaseCircuitWidths_length (x : EndOfPotentialLine.Instance) :
    (staircaseCircuitWidths x).length = staircaseProbeWidth x := by
  simp [staircaseCircuitWidths,staircaseProbeWidth,BooleanCircuit.inputWidth,BooleanCircuit.outputWidth,Nat.add_assoc]

def staircaseInstanceDataFromProbe (input : EndOfPotentialLine.Instance × BooleanCircuit) :
    ContinuousLocalOpt.InstanceData :=
  let (x,c) := input
  let side := staircaseBinarySide x
  let cuts := staircaseProbeCutsFor (staircaseCircuitWidths x)
  let colors := BooleanArithmetic.arithmeticCircuit c
  let potential := staircasePotentialCircuit side cuts colors
  let update := staircaseUpdateCircuit side cuts colors
  ⟨potential,update,⟨1,4*staircaseStepDenominator side*staircaseHeightCap side⟩,⟨8*(side+1),1⟩⟩

def staircaseInstanceFromProbe (input : EndOfPotentialLine.Instance × BooleanCircuit) : ContinuousLocalOpt.Instance :=
  let data := staircaseInstanceDataFromProbe input
  ⟨data,evaluateWeights [] data.potential.gates,evaluateWeights [] data.update.gates⟩

end TFNP.MeteredSubdivision
