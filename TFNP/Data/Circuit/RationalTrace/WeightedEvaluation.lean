import TFNP.Data.Circuit.RationalTrace.PreparedEvaluation
import TFNP.Data.Circuit.RationalTrace.Precision
import TFNP.Data.Circuit.RationalTrace.Weight
import TFNP.Data.BinaryMagnitude
import TFNP.Data.RationalScaling

/-! # Exact polynomial-time evaluation of a circuit with checked multiplication weights -/

namespace TFNP.RationalCircuit

open LinearSystem LinearFixpoint PTime PTime.Encoding PTime.TM

abbrev WeightedEvaluationInput := Circuit × List Rational

private def fieldTicks (q : Rational) : List Unit :=
  [(),(),(),()] ++ magnitudeWidth q.numerator.natAbs ++ magnitudeWidth q.numerator.natAbs ++
    magnitudeWidth q.denominator ++ magnitudeWidth q.denominator

private def precisionTicks (input : WeightedEvaluationInput) : List Unit :=
  (input.1.primitiveValues input.2).flatMap fieldTicks

private def weightTicks (c : Circuit) : List Unit :=
  let axis := () :: c.gates.map (fun _ => ())
  axis.flatMap (fun _ => axis)

def prepareWeightedEvaluation (input : WeightedEvaluationInput) : LinearTraceInput :=
  let (c,point) := input
  let weights := weightTicks c
  let exponent := ((precisionTicks input) ++ c.gates.map (fun _ => ())).flatMap (fun _ => weights)
  let den := powerFor (denominatorProduct (c.primitiveValues point),weights)
  (c,point,den,2*den*powerFor (2,exponent))

def evaluateWeighted (input : WeightedEvaluationInput) : List Rational :=
  let prepared := prepareWeightedEvaluation input
  finishLinearEvaluation (prepared,evaluateScaled prepared)

private theorem magnitudeWidth_size (n : Nat) : (magnitudeWidth n).length = Rational.bitCount n := by
  rw [magnitudeWidth,Rational.bitCount]
  split
  · rfl
  · rw [List.length_cons,magnitudeWidth_size (n/2)]
termination_by n

private theorem fieldTicks_length (q : Rational) : (fieldTicks q).length = q.encodedLength := by
  simp only [fieldTicks,Rational.encodedLength,List.length_append,List.length_cons,List.length_nil,magnitudeWidth_size]
  omega

private theorem precisionTicks_cover (c : Circuit) (point : List Rational) (q : Rational)
    (present : q ∈ c.primitiveValues point) : q.encodedLength ≤ (precisionTicks (c,point)).length := by
  rw [precisionTicks,List.length_flatMap,← fieldTicks_length]
  exact List.single_le_sum (fun n _ => Nat.zero_le n) _ (List.mem_map_of_mem present)

private theorem flatUnits_length (xs ys : List Unit) : (xs.flatMap fun _ => ys).length = xs.length*ys.length := by
  induction xs with
  | nil => simp
  | cons a tail ih =>
    simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.succ_mul, Nat.add_comm]

private theorem weightTicks_length (c : Circuit) : (weightTicks c).length = c.weightLimit := by
  simp only [weightTicks,flatUnits_length,List.length_cons,List.length_map,Circuit.weightLimit]

private theorem prepareWeightedEvaluation_eq (c : Circuit) (point : List Rational) :
    let bits := (precisionTicks (c,point)).length
    let D := denominatorProduct (c.primitiveValues point) ^ c.weightLimit
    prepareWeightedEvaluation (c,point) =
      (c,point,D,2*D*2^((bits+c.gates.length)*c.weightLimit)) := by
  simp only [prepareWeightedEvaluation,powerFor_eq,flatUnits_length,List.length_append,
    List.length_map,weightTicks_length]

private theorem FitsPrecision.toScaled {base level weight : Nat} {r : Rat}
    (h : FitsPrecision base level weight r) (positive : 0 < base) :
    ∃ z : Int, r = Rat.divInt z (base^weight) ∧
      2*z.natAbs < 2*base^weight*2^(level*weight)+1 := by
  let D := base^weight
  let z := scaleToInteger D r
  have denPos : (0 : Rat) < D := by exact_mod_cast Nat.pow_pos (n := weight) positive
  have zRat : (z : Rat) = (D : Rat) * r := scaleToInteger_correct D r h.2.1
  refine ⟨z,?_,?_⟩
  · change r = Rat.divInt z (Int.ofNat D)
    rw [Rat.divInt_eq_div]
    change r = (z : Rat) / (((D : Nat) : Int) : Rat)
    rw [Int.cast_natCast,zRat,mul_comm,mul_div_cancel_right₀ _ denPos.ne']
  · have bound : (z.natAbs : Rat) ≤ (D : Rat) * (2 : Rat)^(level*weight) := by
      rw [Nat.cast_natAbs,Int.cast_abs,zRat,abs_mul,abs_of_pos denPos]
      exact mul_le_mul_of_nonneg_left h.2.2 denPos.le
    have raw : z.natAbs ≤ D * 2^(level*weight) := by exact_mod_cast bound
    have twice := Nat.mul_le_mul_left 2 raw
    change 2*z.natAbs < 2*D*2^(level*weight)+1
    rw [Nat.mul_assoc]
    omega

private theorem normalized_ext (left right : List Rational)
    (leftValid : ∀ q ∈ left, q.valid = true) (rightValid : ∀ q ∈ right, q.valid = true)
    (equal : left.map Rational.toRat = right.map Rational.toRat) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons q qs ih =>
    cases right with
    | nil => simp at equal
    | cons r rs =>
      obtain ⟨entry,tail⟩ := List.cons.inj equal
      have qFields := Rational.fields_of_valid q (leftValid q (List.mem_cons_self ..))
      have rFields := Rational.fields_of_valid r (rightValid r (List.mem_cons_self ..))
      have head : q = r := by
        cases q
        cases r
        exact congrArg₂ Rational.mk (qFields.1.symm.trans ((congrArg Rat.num entry).trans rFields.1))
          (qFields.2.symm.trans ((congrArg Rat.den entry).trans rFields.2))
      rw [head,ih _ (fun v hv => leftValid _ (List.mem_cons_of_mem _ hv))
        (fun v hv => rightValid _ (List.mem_cons_of_mem _ hv)) tail]

theorem evaluateWeighted_eq (c : Circuit) (point : List Rational) (weights : List Nat)
    (checked : c.checkWeights weights = true) (width : point.length = c.inputs.length)
    (validInputs : ∀ q ∈ point, q.valid = true) :
    evaluateWeighted (c,point) = c.evaluate point := by
  let data := c.primitiveValues point
  let bits := (precisionTicks (c,point)).length
  let base := denominatorProduct data
  let D := base ^ c.weightLimit
  let M := 2*D*2^((bits+c.gates.length)*c.weightLimit)
  have valid := checked
  simp only [Circuit.checkWeights,Bool.and_eq_true] at valid
  have checkedCircuit := valid.1.1
  simp only [Circuit.valid,Bool.and_eq_true] at checkedCircuit
  have layout : validGates point.length 0 c.gates = true := width ▸ checkedCircuit.1
  have primitiveValid (q : Rational) (present : q ∈ data) : q.valid = true := by
    rcases List.mem_append.mp present with input | inGates
    · exact validInputs q input
    · obtain ⟨g,member,constant⟩ := List.mem_filterMap.mp inGates
      have literal : Gate.constant q ∈ c.gates := by cases g <;> simp_all [Gate.constantValue]
      obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp literal
      have ready := validGates_ready_at c.inputs.length 0 c.gates checkedCircuit.1 inside
      rw [eq] at ready
      exact ready
  have positive := denominatorProduct_pos data primitiveValid
  have fits (q : Rational) (present : q ∈ c.evaluate point) :
      ∃ z : Int, q.toRat = Rat.divInt z D ∧ 2*z.natAbs < M+1 := by
    obtain ⟨i,inside,eq⟩ := List.mem_iff_getElem.mp present
    have gate : i < c.gates.length := by simpa only [Circuit.evaluate,evaluateGates_length] using inside
    have range := c.arithmetic_precision point bits c.weightLimit valid.1.1 width.symm primitiveValid
      (precisionTicks_cover c point) (c.checkedWeights weights checked).2 i gate
    rw [read,List.getElem?_eq_getElem inside,Option.getD_some,eq] at range
    exact range.toScaled positive
  have traces := evaluateScaled_correct c point D M (Nat.pow_pos positive)
    (fun q h => ((Rational.valid_iff _).mp (validInputs q h)).1) layout fits
  unfold evaluateWeighted
  rw [prepareWeightedEvaluation_eq]
  apply normalized_ext
  · intro q h
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    exact Rational.normalize_valid _
  · exact evaluateGates_valid point [] c.gates
  · simpa only [finishLinearEvaluation,List.map_map,Function.comp_def,Rational.normalize_toRat] using traces

ptime_encoding weightedEvaluationInputEncoding : WeightedEvaluationInput

ptime_compile prepareWeightedEvaluation

noncomputable def evaluateWeightedCertificate :
    @Certificate WeightedEvaluationInput (fun _ => List Rational) weightedEvaluationInputEncoding
      (fun _ => linearTraceOutputEncoding) evaluateWeighted :=
  evaluatePreparedTraceCertificate.comp prepareWeightedEvaluation_tm_certificate

end TFNP.RationalCircuit
