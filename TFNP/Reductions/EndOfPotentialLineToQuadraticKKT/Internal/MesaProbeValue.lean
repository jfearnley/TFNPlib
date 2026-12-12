import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OraclePlaneWords
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ComparisonLeaves
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOutputEvaluation

/-! # Read a reliable probe as a mesa with perturbed intercepts -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa StaircaseSmoothing LinearFixpoint BooleanArithmetic

noncomputable def mesaGain (o : MesaOracle) : Rat :=
  4*((2^o.coefficientWidth.length : Nat) : Rat)/(o.scale.precision : Rat)

def mesaPlaneMinimum (o : MesaOracle) (base : Nat) (operands : Nat × Nat × Nat) (wires : List Nat) : ClippedBlock :=
  let bank := planeBank base operands o.coefficientWidth.length wires
  minBlock bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)

noncomputable def mesaFaceError (o : MesaOracle) (base : Nat) (operands : Nat × Nat × Nat)
    (wires : List Nat) (offset : Nat → Rat) (rails : Rat × Rat × Rat)
    (i : GridAddress o.scale.intervals) (face : Face) : Rat :=
  let bank := planeBank base operands o.coefficientWidth.length wires
  let choose := mesaPlaneMinimum o base operands wires
  let correction := comparisonLeafOffsets false offset bank.2.1 4
  let field := faceIndex face
  let words := planeWords (o.encodedPlanes i) o.coefficientWidth.length field
  mesaGain o*(planeError offset rails words (base+field*planeGateCount o.coefficientWidth.length)+
    (correction[field]?.getD 0))+offset choose.next

noncomputable def perturbedProbeSample (o : MesaOracle) (base : Nat) (operands : Nat × Nat × Nat)
    (wires : List Nat) (offset : Nat → Rat) (rails : Rat × Rat × Rat)
    (i : GridAddress o.scale.intervals) : Sample :=
  {o.gridSample i with intercept := fun f =>
    (o.gridSample i).intercept f+mesaFaceError o base operands wires offset rails i f}

theorem mesaFaceError_bound (o : MesaOracle) (base : Nat) (operands : Nat × Nat × Nat) (wires : List Nat)
    (offset : Nat → Rat) (rails : Rat × Rat × Rat) (noise : Rat) (i : GridAddress o.scale.intervals) (face : Face)
    (bounded : ∀ j, |offset j| ≤ noise)
    (railBounds : |rails.1| ≤ noise ∧ |rails.2.1| ≤ noise ∧ |rails.2.2| ≤ noise) :
    |mesaFaceError o base operands wires offset rails i face| ≤
      128*((2^o.coefficientWidth.length : Nat) : Rat)*noise := by
  let field := faceIndex face
  let cap := ((2^o.coefficientWidth.length : Nat) : Rat)
  let bank := planeBank base operands o.coefficientWidth.length wires
  let corr := comparisonLeafOffsets false offset bank.2.1 4
  let plane := planeError offset rails (planeWords (o.encodedPlanes i) o.coefficientWidth.length field)
    (base+field*planeGateCount o.coefficientWidth.length)
  let minor := corr[field]?.getD 0
  let bump := offset (mesaPlaneMinimum o base operands wires).next
  have w : (1 : Rat) ≤ o.scale.precision := by exact_mod_cast mesaScale_precision_pos o
  have capOne : 1 ≤ cap := by dsimp only [cap]; exact_mod_cast Nat.two_pow_pos o.coefficientWidth.length
  have rho : 0 ≤ noise := (abs_nonneg _).trans (bounded base)
  have gainPos : 0 ≤ mesaGain o := by unfold mesaGain; positivity
  have gainBound : mesaGain o ≤ 4*cap := by
    change 4*cap/(o.scale.precision : Rat) ≤ 4*cap
    exact div_le_self (by linarith only [capOne]) w
  have planeBound : |plane| ≤ 20*noise := planeError_abs_le _ _ _ _ _ bounded railBounds
  have minorBound : |minor| ≤ 8*noise := by
    have fit : field < corr.length := by
      change field < (comparisonLeafOffsets false offset bank.2.1 4).length
      rw [comparisonLeafOffsets_length]
      exact faceIndex_lt face
    have h := comparisonLeafOffsets_bound false offset bank.2.1 4 noise bounded corr[field] (List.getElem_mem fit)
    change |corr[field]?.getD 0| ≤ _
    rw [List.getElem?_eq_getElem fit,Option.getD_some]
    norm_num at h
    linarith only [h]
  have both : |plane+minor| ≤ 28*noise := by linarith only [abs_add_le plane minor,planeBound,minorBound]
  have amplified := mul_le_mul gainBound both (abs_nonneg _) (by linarith only [capOne])
  have tail := abs_add_le (mesaGain o*(plane+minor)) bump
  rw [abs_mul,abs_of_nonneg gainPos] at tail
  have shell := mul_le_mul_of_nonneg_right capOne rho
  have tailBound : |bump| ≤ noise := bounded _
  change |mesaGain o*(plane+minor)+bump| ≤ 128*cap*noise
  nlinarith only [tail,amplified,tailBound,shell,mul_nonneg (by linarith only [capOne] : 0 ≤ cap) rho]

private theorem planeValue_interior (x y : Rat) (words : Bits × Bits × Bits) (error noise : Rat)
    (xBox : 0 ≤ x ∧ x ≤ 1) (yBox : 0 ≤ y ∧ y ≤ 1)
    (signed : |coefficientFraction words.1-1/2| ≤ 1/8 ∧
      |coefficientFraction words.2.1-1/2| ≤ 1/8 ∧ |coefficientFraction words.2.2-1/2| ≤ 1/8)
    (errorBound : |error| ≤ 20*noise) (small : noise ≤ 1/1024) :
    1/4 ≤ planeValue x y words+error ∧ planeValue x y words+error ≤ 3/4 := by
  have term (q f : Rat) (range : 0 ≤ q ∧ q ≤ 1) (prec : |f| ≤ 1/8) : |q*f| ≤ 1/8 := by
    rw [abs_mul,abs_of_nonneg range.1]
    simpa only [one_mul] using mul_le_mul range.2 prec (abs_nonneg _) zero_le_one
  have dx := abs_le.mp (term x _ xBox signed.2.1)
  have dy := abs_le.mp (term y _ yBox signed.2.2)
  have a := abs_le.mp signed.1
  have e := abs_le.mp errorBound
  unfold planeValue
  constructor <;> linarith only [dx.1,dx.2,dy.1,dy.2,a.1,a.2,e.1,e.2,small]

theorem evaluateReliableMesa (o : MesaOracle) (i : GridAddress o.scale.intervals) (v offset : Nat → Rat)
    (base : Nat) (operands : Nat × Nat × Nat) (wires : List Nat) (rails : Rat × Rat × Rat) (noise : Rat)
    (axisEarlier : 1 < base) (operandsEarlier : operands.1 < base ∧ operands.2.1 < base ∧ operands.2.2 < base)
    (wiresEarlier : ∀ w ∈ wires, w < base)
    (xBox : 0 ≤ v 0 ∧ v 0 ≤ 1) (yBox : 0 ≤ v 1 ∧ v 1 ≤ 1)
    (railValues : v operands.1 = 1/2+rails.1 ∧ v operands.2.1 = 1/4+v 0/4+rails.2.1 ∧
      v operands.2.2 = 1/4+v 1/4+rails.2.2)
    (railBounds : |rails.1| ≤ noise ∧ |rails.2.1| ≤ noise ∧ |rails.2.2| ≤ noise)
    (bits : wires.map v = (o.encodedPlanes i).map bit)
    (bounded : ∀ j, |offset j| ≤ noise) (small : noise ≤ 1/1024)
    (steps : GateEquations v offset base (evaluateMesaBlock o base operands wires).gates) :
    let sample := perturbedProbeSample o base operands wires offset rails i
    let out := v (evaluateMesaBlock o base operands wires).output
    out = 1/4+clip (sample.value (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat))
      (fun j => v j.val))/2+offset ((mesaPlaneMinimum o base operands wires).next+1) := by
  let width := o.coefficientWidth.length
  let cap := ((2^width : Nat) : Rat)
  let bank := planeBank base operands width wires
  let choose := mesaPlaneMinimum o base operands wires
  let correction := comparisonLeafOffsets false offset bank.2.1 4
  let p : Point := fun j => v j.val
  let sample := perturbedProbeSample o base operands wires offset rails i
  let words := fun field => planeWords (o.encodedPlanes i) width field
  let error := fun field => planeError offset rails (words field) (base+field*planeGateCount width)
  let intermediate := fun field => planeValue (v 0) (v 1) (words field)+error field
  let leaf := fun field => intermediate field+correction[field]?.getD 0
  let gain := mesaGain o
  let bias := -2*cap/(o.scale.precision : Rat)
  let adjust := fun t => gain*t+bias+offset choose.next
  have len : wires.length = 15*width := by
    simpa only [List.length_map,encodedPlanes_length] using congrArg List.length bits
  have bankEnd : bank.2.1 = base+bank.1.length :=
    planeBank_end base operands width wires axisEarlier operandsEarlier wiresEarlier
  have chooseEnd : choose.next = bank.2.1+choose.gates.length := by
    change (compareBlock false bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)).next = _
    rw [compareBlock_next]
    change _ = bank.2.1+(compareBlock false bank.2.1 (bank.2.2.headD 0) (bank.2.2.drop 1)).gates.length
    rw [compareBlock_length]
  have outputEq := (evaluateMesaBlock_output o v offset base operands wires noise
    (by linarith only [small]) bounded steps bankEnd chooseEnd).1
  let finish := [(scaleGate choose.output ⟨4*(powerFor (2,o.coefficientWidth) : Int),o.scale.precision⟩
      ⟨-2*(powerFor (2,o.coefficientWidth) : Int),o.scale.precision⟩),
    scaleGate choose.next ⟨1,2⟩ ⟨1,4⟩]
  change GateEquations v offset base (bank.1++choose.gates++finish) at steps
  rw [List.append_assoc] at steps
  obtain ⟨bankSteps,tail⟩ := steps.split
  rw [← bankEnd] at tail
  have chooseSteps := tail.split.1
  have signed : ∀ field < 5, |coefficientFraction (words field).1-1/2| ≤ 1/8 ∧
      |coefficientFraction (words field).2.1-1/2| ≤ 1/8 ∧ |coefficientFraction (words field).2.2-1/2| ≤ 1/8 :=
    fun field valid => (oraclePlaneWords_correct o i field valid).2
  have bankValues : bank.2.2.map v = (List.range 5).map intermediate :=
    planeBank_evaluated v offset base operands width wires (o.encodedPlanes i) rails noise
      axisEarlier operandsEarlier wiresEarlier len.ge xBox yBox railValues railBounds bits signed bounded small bankSteps
  have bankLength : bank.2.2.length = 5 := by
    simpa only [List.length_map,List.length_range] using congrArg List.length bankValues
  have range : ∀ j ∈ bank.2.2, 1/4 ≤ v j ∧ v j ≤ 3/4 := by
    intro j present
    have m : v j ∈ (List.range 5).map intermediate := by
      rw [← bankValues]
      exact List.mem_map.mpr ⟨j,present,rfl⟩
    obtain ⟨field,mem,equal⟩ := List.mem_map.mp m
    rw [← equal]
    exact planeValue_interior _ _ _ _ _ xBox yBox (signed field (List.mem_range.mp mem))
      (planeError_abs_le _ _ _ _ _ bounded railBounds) small
  have minEq := compareBlock_leaf_extremum false v offset bank.2.1 bank.2.2
    (fun h => by simp [h] at bankLength) (1/4) (3/4) noise range
    (by rw [bankLength]; norm_num; linarith only [small]) (by rw [bankLength]; norm_num; linarith only [small])
    bounded (by linarith only [small]) chooseSteps
  dsimp only at minEq
  simp only [Bool.false_eq_true,↓reduceIte,bankLength] at minEq
  have min' : ((List.range 5).map leaf).min? = some (v choose.output) := by
    have pack : List.zipWith (fun j e => v j+e) bank.2.2 correction =
        List.zipWith (·+·) (bank.2.2.map v) correction := by rw [List.zipWith_map_left]
    change (List.zipWith (fun j e => v j+e) bank.2.2 correction).min? = some (v choose.output) at minEq
    rw [pack,bankValues,zipWith_range_map 5 intermediate (·+·) correction 0
      (comparisonLeafOffsets_length ..)] at minEq
    exact minEq
  have capPos : 0 < cap := by dsimp only [cap,width]; positivity
  have wPos : (0 : Rat) < o.scale.precision := by exact_mod_cast mesaScale_precision_pos o
  have gainNonneg : 0 ≤ gain := by dsimp only [gain,mesaGain]; positivity
  have faceEq (face : Face) :
      adjust (leaf (faceIndex face)) = sample.piece (meshSize o.scale.intervals)
        (12*(o.scale.intervals : Rat)) p face := by
    let field := faceIndex face
    let nums := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    let coeff := faceNumerators nums face
    have ⟨⟨a,dx,dy⟩,_⟩ := oraclePlaneWords_correct o i field (faceIndex_lt face)
    change coefficientFraction (words field).1 = 1/2+(faceNumerators nums (faceAt field)).1/cap at a
    change coefficientFraction (words field).2.1 = 1/2+(faceNumerators nums (faceAt field)).2.1/cap at dx
    change coefficientFraction (words field).2.2 = 1/2+(faceNumerators nums (faceAt field)).2.2/cap at dy
    rw [show faceAt field = face from faceAt_faceIndex face] at a dx dy
    have alg := planeValue_of_words (v 0) (v 1) (words field) _ coeff a dx dy
    have geom := oracleGrid_piece o i p face
    change affineNumerators o.scale.precision coeff p =
      (o.gridSample i).piece _ _ p face at geom
    have shift : sample.piece (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat)) p face =
        (o.gridSample i).piece (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat)) p face+
          (gain*(error field+correction[field]?.getD 0)+offset choose.next) := by
      cases face <;> simp only [sample,perturbedProbeSample,Sample.piece,Sample.plane,field,error,words,
        mesaFaceError,bank,choose,correction,gain,width] <;> ring
    rw [shift,← geom]
    change gain*(planeValue (v 0) (v 1) (words field)+error field+correction[field]?.getD 0)+bias+offset choose.next = _
    rw [alg]
    dsimp only [gain,mesaGain,bias,affineNumerators,p]
    change 4*cap/(o.scale.precision : Rat)*
      (1/2+((coeff.1 : Rat)+(coeff.2.1 : Rat)*v 0+(coeff.2.2 : Rat)*v 1)/(4*cap)+error field+correction[field]?.getD 0)+
      -2*cap/(o.scale.precision : Rat)+offset choose.next = _
    field_simp
    simp only [cap,width,Fin.val_zero,Fin.val_one]
    ring
  have ⟨member,least⟩ := List.min?_eq_some_iff.mp min'
  have compares (a b : Rat) (h : a ≤ b) : adjust a ≤ adjust b := by
    have mul := mul_le_mul_of_nonneg_left h gainNonneg
    dsimp only [adjust]
    linarith only [mul]
  have agrees : adjust (v choose.output) = sample.value (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat)) p := by
    apply le_antisymm
    · apply sample.le_value
      intro face
      rw [← faceEq face]
      exact compares _ _ (least _ (List.mem_map.mpr ⟨faceIndex face,List.mem_range.mpr (faceIndex_lt face),rfl⟩))
    · obtain ⟨field,mem,eq⟩ := List.mem_map.mp member
      rw [← eq,← faceIndex_faceAt field (List.mem_range.mp mem),faceEq]
      exact sample.value_le_piece _ _ p (faceAt field)
  rw [powerFor_eq] at outputEq
  change v (evaluateMesaBlock o base operands wires).output =
    1/4+clip (sample.value (meshSize o.scale.intervals) (12*(o.scale.intervals : Rat)) p)/2+offset (choose.next+1)
  rw [← agrees]
  exact outputEq

end TFNP.QuadraticKKT.Backpropagation
