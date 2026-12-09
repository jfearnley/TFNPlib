import TFNP.Reductions.LinearFixpointToEndOfLine.GridParameterProgram
import TFNP.Data.Circuit.RationalTrace.PreparedEvaluation

/-! # A certified canonical trace for a linear circuit on a bounded sample -/

namespace TFNP.LinearFixpoint

open RationalCircuit ContinuousLocalOpt PTime PTime.Encoding PTime.TM

abbrev LinearEvaluationInput := Circuit × List Rational × Nat
def prepareLinearEvaluation (input : LinearEvaluationInput) : LinearTraceInput :=
  let (c,point,mesh) := input
  let axes := c.gates.map fun _ => ()
  let width := (measureTicks c ++ axes).flatMap fun _ => axes
  let den := powerFor (mesh*literalDenominatorProduct c,axes)
  let modulus := 2*den*powerFor (2,width)
  (c,point,den,modulus)

theorem prepareLinearEvaluation_eq (c : Circuit) (point : List Rational) (mesh : Nat) :
    prepareLinearEvaluation (c,point,mesh) = (c,point,traceScale c mesh,traceModulus c mesh) := by
  have amount (xs ys : List Unit) : (xs.flatMap fun _ => ys).length = xs.length*ys.length := by
    induction xs with
    | nil => simp
    | cons x rest ih =>
      simp only [List.flatMap_cons,List.length_append,List.length_cons,ih,Nat.succ_mul,Nat.add_comm]
  simp only [prepareLinearEvaluation,powerFor_eq,List.length_map,amount,List.length_append,
    measureTicks_length,traceScale,traceModulus]

def evaluateLinearAtScale (input : LinearEvaluationInput) : List Rational :=
  let prepared := prepareLinearEvaluation input
  finishLinearEvaluation (prepared,evaluateScaled prepared)

private theorem normalizedLists_eq (left right : List Rational)
    (l : ∀ q ∈ left, q.valid = true) (r : ∀ q ∈ right, q.valid = true)
    (same : left.map Rational.toRat = right.map Rational.toRat) : left = right := by
  induction left generalizing right with
  | nil => cases right <;> simp_all
  | cons q rest ih =>
    cases right with
    | nil => simp at same
    | cons p tail =>
      obtain ⟨values,other⟩ := List.cons.inj same
      have qv := Rational.fields_of_valid q (l _ (List.mem_cons_self ..))
      have pv := Rational.fields_of_valid p (r _ (List.mem_cons_self ..))
      have equal : q = p := by
        cases q
        cases p
        simp only [Rational.mk.injEq]
        exact ⟨qv.1.symm.trans (congrArg Rat.num values |>.trans pv.1),
          qv.2.symm.trans (congrArg Rat.den values |>.trans pv.2)⟩
      rw [equal, ih tail (fun q h => l q (List.mem_cons_of_mem _ h))
        (fun q h => r q (List.mem_cons_of_mem _ h)) other]

theorem evaluateLinearAtScale_eq (c : Circuit) (valid : c.valid = true) (linear : LinearBlock 0 c.gates)
    (point : List Rational) (width : point.length = c.inputs.length) (unit : point.all inUnit = true)
    (mesh : Nat) (positive : 0 < mesh) (divides : ∀ q ∈ point, q.denominator ∣ mesh) :
    evaluateLinearAtScale (c,point,mesh) = c.evaluate point := by
  have inputValid (q : Rational) (h : q ∈ point) : 0 < q.denominator :=
    ((Rational.valid_iff _).mp ((inUnit_iff _).mp (List.all_eq_true.mp unit q h)).1).1
  have ready : validGates point.length 0 c.gates = true := by
    rw [width]
    exact (Bool.and_eq_true_iff.mp valid).1
  have denPositive := traceScale_pos c valid mesh positive
  have exactTrace := evaluateScaled_correct c point (traceScale c mesh) (traceModulus c mesh)
    denPositive inputValid ready (linearTrace_scaled c valid linear point width unit mesh positive divides)
  unfold evaluateLinearAtScale
  rw [prepareLinearEvaluation_eq]
  apply normalizedLists_eq
  · intro q present
    obtain ⟨raw,_,rfl⟩ := List.mem_map.mp present
    exact Rational.normalize_valid _
  · intro q present
    exact evaluateGates_valid point [] c.gates q present
  · simpa only [finishLinearEvaluation,List.map_map,Function.comp_def,Rational.normalize_toRat] using exactTrace

ptime_encoding linearEvaluationEncoding : LinearEvaluationInput
ptime_compile prepareLinearEvaluation
noncomputable def evaluateLinearAtScaleCertificate :
    @Certificate LinearEvaluationInput (fun _ => List Rational)
      linearEvaluationEncoding (fun _ => linearTraceOutputEncoding) evaluateLinearAtScale :=
  evaluatePreparedTraceCertificate.comp prepareLinearEvaluation_tm_certificate

end TFNP.LinearFixpoint
