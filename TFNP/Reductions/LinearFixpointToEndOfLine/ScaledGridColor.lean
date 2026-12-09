import TFNP.Reductions.LinearFixpointToEndOfLine.GridColorProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.KuhnMesh
import TFNP.Reductions.LinearFixpointToEndOfLine.ScaledParameters
import TFNP.Data.Circuit.RationalTrace.PreparedEvaluation

/-!
# Grid colors through a bounded integer trace

The forward path uses exact comparisons between rational values
represented with a common denominator. A separate theorem calculates
sufficient denominator and modulus parameters for the linear circuit.
-/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt

def clippedGridSample (input : Nat × List Nat) : List Rational :=
  let (mesh,weights) := input
  samplePoint mesh (weights.map (min mesh))

def gridColorWithScale (input : Circuit × Nat × Nat × Nat × List Nat) : Nat :=
  let (c,mesh,den,modulus,weights) := input
  let sample := clippedGridSample (mesh,weights)
  let values := scaledValues den (evaluateScaled (c,sample,den,modulus))
  displacementLabel (c,mesh,weights,values)

private theorem clippedGridSample_eq {n : Nat} (mesh : Nat) (point : Fin n → Int) :
    clippedGridSample (mesh,List.ofFn fun i => (Kuhn.weight point i).toNat) =
      samplePoint mesh (gridCoordinates mesh point) := by
  simp only [clippedGridSample, List.map_ofFn, gridCoordinates, Function.comp_def]

theorem clippedGridSample_unit (mesh : Nat) (positive : 0 < mesh) (weights : List Nat) :
    (clippedGridSample (mesh,weights)).all inUnit = true := by
  apply List.all_eq_true.mpr
  intro q present
  unfold clippedGridSample at present
  obtain ⟨v, smaller, rfl⟩ := List.mem_map.mp present
  obtain ⟨k, _, rfl⟩ := List.mem_map.mp smaller
  apply (inUnit_iff _).mpr
  refine ⟨Rational.normalize_valid _, ?_⟩
  rw [Rational.normalize_toRat, Rational.toRat_eq_div]
  change 0 ≤ ((min mesh k : Nat) : Rat) / mesh ∧ ((min mesh k : Nat) : Rat) / mesh ≤ 1
  have den : (0 : Rat) < mesh := by exact_mod_cast positive
  refine ⟨div_nonneg (Nat.cast_nonneg _) den.le, (div_le_iff₀ den).mpr ?_⟩
  rw [one_mul]
  exact_mod_cast Nat.min_le_left mesh k

theorem clippedGridSample_dvd (mesh : Nat) (weights : List Nat)
    (q : Rational) (present : q ∈ clippedGridSample (mesh,weights)) : q.denominator ∣ mesh := by
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp present
  let raw : Rational := ⟨Int.ofNat v,mesh⟩
  have normal := (Rational.fields_of_valid raw.normalize (Rational.normalize_valid _)).2
  rw [Rational.normalize_toRat] at normal
  simp only [raw, Rational.toRat, Rat.mkRat_eq_divInt] at normal
  have relation := Rat.den_dvd (Int.ofNat v) (Int.ofNat mesh)
  change ((Rat.divInt (Int.ofNat v) (mesh : Int)).den : Int) ∣ (mesh : Int) at relation
  rw [normal] at relation
  simpa only [Int.natAbs_natCast] using Int.natAbs_dvd_natAbs.mpr relation

private theorem scaledRead_pos (den : Nat) (positive : 0 < den) (nums : List Int) (wire : Nat) :
    0 < (RationalCircuit.read (scaledValues den nums) wire).denominator := by
  unfold RationalCircuit.read
  cases whereValue : (scaledValues den nums)[wire]? with
  | none => simp [Rational.zero]
  | some value =>
    simp only [Option.getD_some]
    exact scaledValues_pos den positive nums value (List.mem_of_getElem? whereValue)

private theorem clamp_pos (q : Rational) (positive : 0 < q.denominator) :
    0 < (clamp q).denominator := by
  unfold clamp
  split
  · decide
  · split
    · decide
    · exact positive

theorem gridColorWithScale_correct {n : Nat} {side : Int} (c : Circuit)
    (valid : c.valid = true) (linear : LinearBlock 0 c.gates) (width : n = c.inputs.length)
    (mesh : Nat) (positive : 0 < mesh) (point : Fin n → Int)
    (inside : Kuhn.InOrderedSimplex side point) :
    gridColorWithScale (c,mesh,traceScale c mesh,traceModulus c mesh,
      List.ofFn fun i => (Kuhn.weight point i).toNat) = (gridColor c mesh point).val := by
  let weights := List.ofFn fun i => (Kuhn.weight point i).toNat
  let sample := clippedGridSample (mesh,weights)
  let den := traceScale c mesh
  let modulus := traceModulus c mesh
  let nums := evaluateScaled (c,sample,den,modulus)
  let values := scaledValues den nums
  have amount : sample.length = c.inputs.length := by
    simpa only [sample, clippedGridSample, samplePoint_length, List.length_map, weights, List.length_ofFn] using width
  have unit := clippedGridSample_unit mesh positive weights
  have portsPos (q : Rational) (h : q ∈ sample) : 0 < q.denominator :=
    ((Rational.valid_iff _).mp ((inUnit_iff _).mp (List.all_eq_true.mp unit q h)).1).1
  have ready := (Bool.and_eq_true_iff.mp valid).1
  have denPos := traceScale_pos c valid mesh positive
  have scaleExact : values.map Rational.toRat = (c.evaluate sample).map Rational.toRat := by
    apply evaluateScaled_correct c sample den modulus denPos portsPos
    · rw [amount]
      exact ready
    · exact linearTrace_scaled c valid linear sample amount unit mesh positive (clippedGridSample_dvd mesh weights)
  change displacementLabel (c,mesh,weights,values) = _
  apply displacementLabel_eq_gridColor c mesh positive point inside values
  · intro i
    exact clamp_pos _ (scaledRead_pos den denPos nums _)
  · intro i
    let wire := c.outputs[i.val]?.getD 0
    have canonicalPos := ((Rational.valid_iff _).mp (c.evaluated_read_valid sample wire)).1
    have same := read_toRat_eq_of_map scaleExact wire
    have sampleEq : sample = samplePoint mesh (gridCoordinates mesh point) := clippedGridSample_eq mesh point
    change (clamp (RationalCircuit.read values wire)).toRat = (clamp (RationalCircuit.read (c.evaluate _) wire)).toRat
    rw [clamp_eq (scaledRead_pos den denPos nums wire), ← sampleEq, clamp_eq canonicalPos, same]

ptime_compile clippedGridSample
private abbrev ColorInput := Circuit × Nat × Nat × Nat × List Nat
private abbrev EvalInput := Circuit × List Rational × Nat × Nat
private def prepareEvaluation (input : ColorInput) : EvalInput :=
  let (c,mesh,den,modulus,weights) := input
  (c,clippedGridSample (mesh,weights),den,modulus)

private def colorEvaluated (input : ColorInput × List Int) : Nat :=
  let ((c,mesh,den,_,weights),wireNums) := input
  displacementLabel (c,mesh,weights,scaledValues den wireNums)

ptime_compile prepareEvaluation
ptime_compile colorEvaluated

open PTime PTime.Encoding PTime.TM

ptime_encoding gridColorInputEncoding : ColorInput
ptime_encoding colorEvaluatedEncoding : ColorInput × List Int

set_option maxHeartbeats 1600000 in
noncomputable def gridColorWithScaleCertificate :
    @Certificate ColorInput (fun _ => Nat) gridColorInputEncoding (fun _ => natBinaryEncoding)
      gridColorWithScale := by
  let eval : @Certificate ColorInput (fun _ => List Int) gridColorInputEncoding
      (fun _ => wireNumbersEncoding) (evaluateScaled ∘ prepareEvaluation) :=
    certifiedScaledEvaluation_tm_certificate.comp prepareEvaluation_tm_certificate
  let keep := Certificate.identity gridColorInputEncoding
  let pack : PairInput gridColorInputEncoding wireNumbersEncoding :=
    PairInput.ofCanonical colorEvaluatedEncoding (by
      intro args wires
      change constructor 0 (gridColorInputEncoding.encode args ++
        (wireNumbersEncoding.encode wires ++ [])) = _
      simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])
  let joined : @Certificate (ColorInput × List Int) (fun _ => Nat)
      (pairEncoding gridColorInputEncoding wireNumbersEncoding) (fun _ => natBinaryEncoding)
      colorEvaluated := pack.adapt colorEvaluated_tm_certificate
  exact joined.comp (PairCertificate.pair keep eval)

end TFNP.LinearFixpoint
