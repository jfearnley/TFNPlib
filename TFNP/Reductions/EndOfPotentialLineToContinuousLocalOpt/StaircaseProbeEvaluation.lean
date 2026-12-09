import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticSemantics
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeExactness
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseCircuitProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseNormalization

/-! # Evaluate all probes against the same interpolated height and velocity -/

namespace TFNP.MeteredSubdivision

open RationalCircuit ContinuousLocalOpt

structure StencilLookup (x : EndOfPotentialLine.Instance) (c : BooleanCircuit) : Prop where
  valid : c.valid = true
  inputWidth : c.inputWidth = 2*staircaseProbeWidth x
  outputWidth : c.outputWidth = 45
  evaluates : ∀ a b : Nat, a < 2^staircaseProbeWidth x → b < 2^staircaseProbeWidth x →
    c.eval (gridAddress (staircaseProbeWidth x) a ++ gridAddress (staircaseProbeWidth x) b) =
      queryStencilColors (x,(a,b))

private theorem stepDenominator_value (side : Nat) :
    (staircaseStepDenominator side : ℚ) = 10*(staircaseChartBound side+1) := by
  unfold staircaseStepDenominator staircaseChartBound
  push_cast
  ring

private theorem heightCap_value (side : Nat) :
    (staircaseHeightCap side : ℚ) = staircaseHeightLimit side := by
  unfold staircaseHeightCap staircaseHeightLimit
  push_cast
  rfl

theorem staircaseConstants_evaluated (ports values : Nat → ℚ) (side : Nat)
    (constants : Evaluated ports values 0 (staircaseConstants side)) :
    staircaseInputRails.Reads values side (side*ports 0) (side*ports 1) ∧
    values 1 = 1 ∧ values 7 = 1/(side : ℚ) ∧ values 8 = 1/staircaseHeightLimit side ∧
    values 9 = staircaseStepSize side ∧ values 12 = ports 2 := by
  have zero : values 0 = 0 := constants 0 (by change 0 < 15; decide)
  have one : values 1 = 1 := constants 1 (by change 1 < 15; decide)
  have two : values 2 = 2 := constants 2 (by change 2 < 15; decide)
  have margin : values 3 = probeMargin := by
    have eq : values 3 = (⟨1,32⟩ : Rational).toRat := constants 3 (by change 3 < 15; decide)
    norm_num [Rational.toRat_eq_div,probeMargin] at eq ⊢
    exact eq
  have inv : values 4 = 1/probeMargin := by
    have eq : values 4 = (⟨32,1⟩ : Rational).toRat := constants 4 (by change 4 < 15; decide)
    norm_num [Rational.toRat_eq_div,probeMargin] at eq ⊢
    exact eq
  have sideVal : values 5 = (⟨(side : ℤ),1⟩ : Rational).toRat := constants 5 (by change 5 < 15; decide)
  have double : values 6 = (⟨2*(side : ℤ),1⟩ : Rational).toRat := constants 6 (by change 6 < 15; decide)
  have recip : values 7 = (⟨1,side⟩ : Rational).toRat := constants 7 (by change 7 < 15; decide)
  have recipHeight : values 8 = (⟨1,staircaseHeightCap side⟩ : Rational).toRat :=
    constants 8 (by change 8 < 15; decide)
  have stepVal : values 9 = (⟨1,staircaseStepDenominator side⟩ : Rational).toRat :=
    constants 9 (by change 9 < 15; decide)
  have px : values 10 = ports 0 := constants 10 (by change 10 < 15; decide)
  have py : values 11 = ports 1 := constants 11 (by change 11 < 15; decide)
  have z : values 12 = ports 2 := constants 12 (by change 12 < 15; decide)
  have scaledX : values 13 = values 5*values 10 := constants 13 (by change 13 < 15; decide)
  have scaledY : values 14 = values 5*values 11 := constants 14 (by change 14 < 15; decide)
  simp only [Rational.toRat_eq_div,Int.cast_mul,Int.cast_natCast,Int.cast_ofNat,Nat.cast_one,Int.cast_one,
    div_one,heightCap_value,stepDenominator_value] at sideVal double recip recipHeight stepVal
  change values 9 = staircaseStepSize side at stepVal
  rw [px,sideVal] at scaledX
  rw [py,sideVal] at scaledY
  exact ⟨⟨⟨zero,one,margin,inv⟩,scaledX,scaledY,double,two,zero⟩,one,recip,recipHeight,stepVal,z⟩

def staircaseProbeAt (width : Nat) (colors : Circuit) (i : Fin 5) : StencilPins :=
  probeArithmeticOutputs (probeArithmeticLayout
    (15+probeArithmeticWidth width colors.gates.length*i.val) width colors.gates.length)

theorem staircaseProbeOutputs_ofFn (cuts : List Nat) (colors : Circuit) :
    staircaseProbeOutputs cuts colors = List.ofFn (staircaseProbeAt cuts.length colors) := by
  apply List.ext_getElem
  · simp only [staircaseProbeOutputs,List.length_map,List.length_range,List.length_ofFn]
  · intro i left right
    have index : i < 5 := by rwa [List.length_ofFn] at right
    simp only [staircaseProbeOutputs,staircaseProbeAt,List.getElem_map,List.getElem_range,List.getElem_ofFn]

theorem staircaseProbeBank_evaluated (x : EndOfPotentialLine.Instance) (c : BooleanCircuit) (lookup : StencilLookup x c)
    (p : Point) (inside : InCube p) (ports values : Nat → ℚ)
    (read : staircaseInputRails.Reads values (staircaseSide x) (staircaseSide x*p 0) (staircaseSide x*p 1))
    (body : Evaluated ports values 15
      (staircaseProbeBank (probeCuts (staircaseProbeWidth x)) (BooleanArithmetic.arithmeticCircuit c))) :
    let side := staircaseSide x
    let path := staircasePicture x
    let px := (side : ℚ)*p 0
    let py := (side : ℚ)*p 1
    let output := staircaseProbeAt (staircaseProbeWidth x) (BooleanArithmetic.arithmeticCircuit c)
    ∃ good : Finset (Fin 5), 3 ≤ good.card ∧ ∀ i ∈ good,
      values (output i).left = staircaseHeight side path px py ∧
      values (output i).center = (staircaseVelocity path px py).1 ∧
      values (output i).right = (staircaseVelocity path px py).2 := by
  let side := staircaseSide x
  let path := staircasePicture x
  let px := (side : ℚ)*p 0
  let py := (side : ℚ)*p 1
  let width := staircaseProbeWidth x
  let cuts := probeCuts width
  let colors := BooleanArithmetic.arithmeticCircuit c
  let blockSize := probeArithmeticWidth width colors.gates.length
  let blocks := fun i => probeArithmeticGates staircaseInputRails (15+blockSize*i) i cuts colors
  let output := staircaseProbeAt width colors
  obtain ⟨x0,xSide,y0,ySide⟩ := scaledPoint_in_box side p inside
  have fit (z : ℚ) (zSide : z ≤ side) : (⌊z⌋ : ℤ).toNat+1 < 2^width := by
    have integral : (⌊z⌋ : ℤ) ≤ side := by
      exact_mod_cast (show (⌊z⌋ : ℚ) ≤ side from (Int.floor_le z).trans zSide)
    have natural : (⌊z⌋ : ℤ).toNat ≤ side := Int.toNat_le.mpr integral
    exact (Nat.add_le_add_right natural 1).trans_lt (staircaseProbeWidth_fits x)
  let xf := px-(⌊px⌋ : ℚ)
  let yf := py-(⌊py⌋ : ℚ)
  have xfSmall : xf < 1 := by have h := Int.lt_floor_add_one px; dsimp only [xf]; linarith only [h]
  have yfSmall : yf < 1 := by have h := Int.lt_floor_add_one py; dsimp only [yf]; linarith only [h]
  obtain ⟨good,majority,safe⟩ := goodProbes_count xf yf xfSmall yfSmall
  refine ⟨good,majority,?_⟩
  intro i present
  obtain ⟨safeX,safeY⟩ := safe i present
  obtain ⟨a,b,fitA,fitB,exactA,exactB,interpolation⟩ :=
    safeProbe_coordinates width px py i x0 y0 (fit px xSide) (fit py ySide) safeX safeY
  have length (k : Nat) : (blocks k).length = blockSize := by
    dsimp only [blocks]
    rw [probeArithmeticGates_length,probeCuts_length]
  have schedule : Evaluated ports values 15 ((List.range' 0 5).flatMap blocks) := by
    simpa only [staircaseProbeBank,probeCuts_length,List.range_eq_range'] using body
  have steps := Evaluated.rangeBlocks length (base := 15) (first := 0)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using schedule) i.val
      (by rw [← List.range_eq_range']; exact List.mem_range.mpr i.isLt)
  have sampleValues := (lookup.evaluates a b fitA fitB).trans (queryStencilColors_correct x a b)
  obtain ⟨height,horizontal,vertical⟩ := probeArithmeticGates_evaluated staircaseInputRails side
    (15+blockSize*i.val) width px py i a b c path read lookup.valid sampleValues fitA fitB exactA exactB steps
  rw [interpolation] at height horizontal vertical
  exact ⟨height,horizontal,vertical⟩

end TFNP.MeteredSubdivision
