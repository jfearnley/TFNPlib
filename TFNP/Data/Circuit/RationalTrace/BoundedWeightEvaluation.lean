import TFNP.Data.Circuit.RationalTrace.WeightBlocks
import TFNP.Data.Circuit.RationalTrace.ScaledEvaluation

/-! # Polynomial-time evaluation of a bounded multiplication-weight vector

A circuit for the weight recurrence replaces products by sums and the
other binary gates by maxima. The bounded integer evaluator runs it at
scale one. The modulus is large enough to preserve every admissible weight.
-/

namespace TFNP.RationalCircuit

def Gate.weightGate : Gate → Gate
  | .input _ | .constant _ => .constant Rational.one
  | .mul a b => .add a b
  | .add a b | .sub a b | .min a b | .max a b => .max a b

def Circuit.weightCircuit (c : Circuit) : Circuit := ⟨[],c.gates.map Gate.weightGate,[]⟩

def prepareWeightEvaluation (c : Circuit) : Circuit × List Rational × Nat × Nat :=
  (c.weightCircuit,[],1,2*c.weightLimit+1)

def finishWeightEvaluation (values : List Int) : List Nat := values.map Int.toNat

def boundedWeights (c : Circuit) : List Nat :=
  finishWeightEvaluation (evaluateScaled (prepareWeightEvaluation c))

private theorem weightGate_ready {g : Gate} {ports fresh : Nat}
    (valid : g.ready ports fresh = true) : g.weightGate.ready 0 fresh = true := by
  cases g with
  | input _ | constant _ =>
    change Rational.one.valid = true
    exact (Rational.valid_iff _).mpr ⟨by decide,by simp [Rational.one]⟩
  | add _ _ | sub _ _ | mul _ _ | min _ _ | max _ _ => exact valid

private theorem weightGates_valid (gates : List Gate) (ports fresh : Nat)
    (valid : validGates ports fresh gates = true) :
    validGates 0 fresh (gates.map Gate.weightGate) = true := by
  induction gates generalizing fresh with
  | nil => rfl
  | cons g gs ih =>
    obtain ⟨head,tail⟩ := Bool.and_eq_true_iff.mp valid
    exact Bool.and_eq_true_iff.mpr ⟨weightGate_ready head,ih _ tail⟩

private theorem weightGate_correct (g : Gate) (ports fresh : Nat) (values : Nat → Rat)
    (weights : Nat → Nat) (valid : g.ready ports fresh = true)
    (prior : ∀ i < fresh, values i = weights i) :
    g.weightGate.eval (fun _ => 0) values = (g.weight weights : Rat) := by
  cases g with
  | input _ | constant _ => exact Rational.toRat_one
  | add a b | sub a b | mul a b | min a b | max a b =>
    obtain ⟨aReady,bReady⟩ := Bool.and_eq_true_iff.mp valid
    have ha := prior a (of_decide_eq_true aReady)
    have hb := prior b (of_decide_eq_true bReady)
    simp only [Gate.weightGate,Gate.eval,Gate.weight,ha,hb,Nat.cast_add,Nat.cast_max]

private theorem weightCircuit_exact (c : Circuit) (valid : c.valid = true) :
    (c.weightCircuit.evaluate []).map Rational.toRat = (evaluateWeights [] c.gates).map (fun n : Nat => (n : Rat)) := by
  let lhs := c.weightCircuit.evaluate []
  let rhs := evaluateWeights [] c.gates
  have shape := (Bool.and_eq_true_iff.mp valid).1
  have layout := weightGates_valid c.gates c.inputs.length 0 shape
  have weightedValid : c.weightCircuit.valid = true := Bool.and_eq_true_iff.mpr ⟨layout,rfl⟩
  have trace := c.weightCircuit.evaluated [] weightedValid rfl rfl
  have lhsLength : lhs.length = c.gates.length := by
    simp only [lhs,Circuit.evaluate,Circuit.weightCircuit,evaluateGates_length,List.length_map]
  have rhsLength : rhs.length = c.gates.length := evaluateWeights_length [] c.gates
  have atIndex (i : Nat) (hi : i < c.gates.length) : (read lhs i).toRat = readWeight rhs i := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      have weightedIndex : i < c.weightCircuit.gates.length := by
        simpa only [Circuit.weightCircuit,List.length_map] using hi
      have eval := trace i weightedIndex
      simp only [Circuit.weightCircuit,List.getElem_map,Nat.zero_add] at eval
      have evaluated : (read lhs i).toRat = c.gates[i].weightGate.eval (fun _ => 0)
          (fun j => (read lhs j).toRat) := by
        have zeroPorts : (fun j : Nat => (read [] j).toRat) = (fun _ => 0) := funext fun _ => Rational.toRat_zero
        rw [zeroPorts] at eval
        exact eval
      have ready := validGates_ready_at c.inputs.length 0 c.gates shape hi
      rw [Nat.zero_add] at ready
      rw [evaluated,weightGate_correct _ c.inputs.length i _ _ ready (fun j before =>
        ih j before (before.trans hi)), c.evaluatedWeight valid hi]
  change lhs.map Rational.toRat = rhs.map (fun n : Nat => (n : Rat))
  apply List.ext_getElem
  · simp only [List.length_map,lhsLength,rhsLength]
  · intro i hl hr
    have hi : i < c.gates.length := by simpa only [List.length_map,lhsLength] using hl
    simp only [List.getElem_map]
    exact (by simpa only [read,readWeight,List.getElem?_eq_getElem (lhsLength ▸ hi),
      List.getElem?_eq_getElem (rhsLength ▸ hi),Option.getD_some] using atIndex i hi)

theorem boundedWeights_eq (c : Circuit) (checked : c.checkWeights (evaluateWeights [] c.gates) = true) :
    boundedWeights c = evaluateWeights [] c.gates := by
  let weights := evaluateWeights [] c.gates
  let raw := evaluateScaled (prepareWeightEvaluation c)
  have valid := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp checked).1).1
  have bounds := (c.checkedWeights weights checked).2
  have exactWeights := weightCircuit_exact c valid
  have exactScaled : (scaledValues 1 raw).map Rational.toRat = (c.weightCircuit.evaluate []).map Rational.toRat := by
    apply evaluateScaled_correct c.weightCircuit [] 1 (2*c.weightLimit+1) (by decide) (by simp)
    · exact weightGates_valid c.gates c.inputs.length 0 (Bool.and_eq_true_iff.mp valid).1
    · intro q hq
      have result : q.toRat ∈ weights.map (fun n : Nat => (n : Rat)) := by
        rw [← exactWeights]
        exact List.mem_map_of_mem hq
      obtain ⟨n,hn,eq⟩ := List.mem_map.mp result
      obtain ⟨i,inside,rfl⟩ := List.mem_iff_getElem.mp hn
      have bound := bounds i (evaluateWeights_length [] c.gates ▸ inside)
      rw [show readWeight weights i = weights[i] by simp only [readWeight,List.getElem?_eq_getElem inside,
        Option.getD_some]] at bound
      refine ⟨(weights[i] : Int),?_,?_⟩
      · simpa [Rat.divInt_eq_div] using eq.symm
      · simp only [Int.natAbs_natCast]
        omega
  have same := exactScaled.trans exactWeights
  have intCast (z : Int) : (⟨z,1⟩ : Rational).toRat = (z : Rat) := by
    simp only [Rational.toRat_eq_div,Nat.cast_one,div_one]
  simp only [scaledValues,List.map_map,Function.comp_def,intCast] at same
  have castSame : raw = weights.map Int.ofNat := by
    apply List.map_injective_iff.mpr (Int.cast_injective (α := Rat))
    rw [List.map_map]
    change raw.map (fun z : Int => (z : Rat)) = weights.map (fun n : Nat => ((n : Int) : Rat))
    simpa only [Int.cast_natCast] using same
  change raw.map Int.toNat = weights
  rw [castSame,List.map_map]
  exact List.map_id _

end TFNP.RationalCircuit
