import TFNP.Data.CenteredResidue
import TFNP.Data.Circuit.RationalTrace.Values
import PTime.Compile

/-!
# Circuit evaluation over a shared integer scale

Store only a signed integer per wire. A positive common denominator
turns those integers into rational values for the next gate. Reducing
each numerator modulo an explicit modulus keeps the accumulator
bounded. If the intended numerator fits, the stored value is exact.
-/

namespace TFNP.RationalCircuit

open LinearSystem

def scaledValues (den : Nat) (nums : List Int) : List Rational :=
  nums.map fun x => ⟨x,den⟩

def scaledTraceTick (ports : List Rational) (den modulus : Nat) (state : List Int)
    (gate : Gate) : List Int :=
  let raw := gate.step ports (scaledValues den state)
  let numerator := raw.numerator * Int.ofNat den / Int.ofNat raw.denominator
  state ++ [symmetricResidue modulus numerator]

def evaluateScaled (input : Circuit × List Rational × Nat × Nat) : List Int :=
  let (c,ports,den,modulus) := input
  c.gates.foldl (scaledTraceTick ports den modulus) []

private theorem scaleNumerator_exact (raw : Rational) (den : Nat) (z : Int)
    (positive : 0 < raw.denominator) (scalePositive : 0 < den)
    (value : raw.toRat = Rat.divInt z den) :
    raw.numerator * Int.ofNat den / Int.ofNat raw.denominator = z := by
  have d : (raw.denominator : Rat) ≠ 0 := by exact_mod_cast positive.ne'
  have D : (den : Rat) ≠ 0 := by exact_mod_cast scalePositive.ne'
  rw [Rational.toRat_eq_div, Rat.divInt_eq_div, Int.cast_natCast] at value
  have cross : (raw.numerator : Rat) * den = (z : Rat) * raw.denominator :=
    (div_eq_div_iff d D).mp value
  have equation : raw.numerator * (den : Int) = z * (raw.denominator : Int) := by
    exact_mod_cast cross
  change (raw.numerator * (den : Int)) / (raw.denominator : Int) = z
  rw [equation]
  exact Int.mul_ediv_cancel z (show (raw.denominator : Int) ≠ 0 by exact_mod_cast positive.ne')

theorem read_toRat_eq_of_map {left right : List Rational}
    (same : left.map Rational.toRat = right.map Rational.toRat) (i : Nat) :
    (read left i).toRat = (read right i).toRat := by
  have h := congrArg (fun (qs : List Rat) => qs[i]?.getD 0) same
  unfold read
  simp only [List.getElem?_map] at h
  cases a : left[i]? <;> cases b : right[i]? <;>
    simp only [a,b,Option.map_none,Option.map_some,Option.getD_some,Option.getD_none,Rational.toRat_zero] at h ⊢ <;>
    exact h

theorem scaledValues_pos (den : Nat) (positive : 0 < den) (nums : List Int)
    (q : Rational) (present : q ∈ scaledValues den nums) : 0 < q.denominator := by
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp present
  exact positive

theorem scaledTraceFold_correct (ports before : List Rational) (gates : List Gate)
    (state : List Int) (den modulus : Nat) (denPos : 0 < den)
    (portsPos : ∀ q ∈ ports, 0 < q.denominator) (beforePos : ∀ q ∈ before, 0 < q.denominator)
    (syntaxOk : validGates ports.length before.length gates = true)
    (prior : (scaledValues den state).map Rational.toRat = before.map Rational.toRat)
    (fits : ∀ q ∈ evaluateGates ports before gates, ∃ z : Int, q.toRat = Rat.divInt z den ∧
      2*z.natAbs < modulus+1) :
    (scaledValues den (gates.foldl (scaledTraceTick ports den modulus) state)).map Rational.toRat =
      (before ++ evaluateGates ports before gates).map Rational.toRat := by
  induction gates generalizing before state with
  | nil => simpa [evaluateGates] using prior
  | cons gate tail ih =>
    let raw := gate.step ports before
    let result := raw.normalize
    let updated := before ++ [result]
    simp only [validGates, Bool.and_eq_true] at syntaxOk
    have priorLength := congrArg List.length prior
    simp only [scaledValues, List.length_map] at priorLength
    have scaledReady : gate.ready ports.length (scaledValues den state).length = true := by
      simpa only [scaledValues, List.length_map, priorLength] using syntaxOk.1
    let scaledGate := gate.step ports (scaledValues den state)
    have rawCorrect := gate.step_correct ports before portsPos beforePos syntaxOk.1
    have scaledCorrect := gate.step_correct ports _ portsPos (scaledValues_pos den denPos state) scaledReady
    have sameValue : scaledGate.toRat = raw.toRat := by
      rw [scaledCorrect.2, rawCorrect.2]
      congr 1
      funext i
      exact read_toRat_eq_of_map prior i
    obtain ⟨z, exactValue, allowed⟩ := fits result (List.mem_cons_self ..)
    have scaledValue : scaledGate.toRat = Rat.divInt z den := by
      rw [sameValue, ← Rational.normalize_toRat raw]
      exact exactValue
    have exactScale := scaleNumerator_exact scaledGate den z scaledCorrect.1 denPos scaledValue
    have residue : symmetricResidue modulus z = z := symmetricResidue_eq_of_cast _ _ _ rfl allowed
    have tick : scaledTraceTick ports den modulus state gate = state ++ [z] := by
      unfold scaledTraceTick
      dsimp only
      rw [show _ = z from exactScale, residue]
    have inTail : ∀ q ∈ evaluateGates ports updated tail, ∃ z : Int,
        q.toRat = Rat.divInt z den ∧ 2*z.natAbs < modulus+1 := fun q h => fits q (List.mem_cons_of_mem _ h)
    have updatedPos (q : Rational) (h : q ∈ updated) : 0 < q.denominator := by
      rcases List.mem_append.mp h with old | new
      · exact beforePos q old
      · obtain rfl := List.mem_singleton.mp new
        exact ((Rational.valid_iff _).mp (Rational.normalize_valid _)).1
    have tailReady : validGates ports.length updated.length tail = true := by
      simpa only [updated, List.length_append, List.length_cons, List.length_nil] using syntaxOk.2
    have updatedMatches : (scaledValues den (state ++ [z])).map Rational.toRat = updated.map Rational.toRat := by
      simp only [scaledValues, updated, List.map_append, List.map_cons, List.map_nil]
      exact congrArg₂ (· ++ ·) prior (congrArg (fun q => [q]) exactValue.symm)
    rw [List.foldl_cons, tick, ih updated (state ++ [z]) updatedPos tailReady updatedMatches inTail]
    simp [updated, evaluateGates, result, raw, List.append_assoc]

theorem evaluateScaled_correct (c : Circuit) (ports : List Rational) (den modulus : Nat)
    (denPos : 0 < den) (portsPos : ∀ q ∈ ports, 0 < q.denominator)
    (syntaxOK : validGates ports.length 0 c.gates = true)
    (fits : ∀ q ∈ c.evaluate ports, ∃ z : Int, q.toRat = Rat.divInt z den ∧ 2*z.natAbs < modulus+1) :
    (scaledValues den (evaluateScaled (c,ports,den,modulus))).map Rational.toRat =
      (c.evaluate ports).map Rational.toRat := by
  simpa only [evaluateScaled, Circuit.evaluate, List.nil_append] using
    scaledTraceFold_correct ports [] c.gates [] den modulus denPos portsPos (by simp) syntaxOK rfl fits


end TFNP.RationalCircuit

namespace TFNP.RationalCircuit

open PTime SourceMeasurement Number

set_option ptime.aara.maxSizeDegree 2
ptime_source_fold_profile evaluateScaled for certifiedScaledEvaluation at scaledTraceTick as arithmeticFold

private def intListSize : List Int → Nat
  | [] => 1
  | x :: xs => 2 + intBits x + intListSize xs

private theorem intListSize_encoded (xs : List Int) :
    arithmeticFold.accumulatorSize xs = intListSize xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    change 1 + ((1 + intBits x) + (arithmeticFold.accumulatorSize xs + 0)) = _
    rw [ih, intListSize]
    omega

private theorem intListSize_length (xs : List Int) : xs.length ≤ intListSize xs := by
  induction xs with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.length_cons, intListSize]
    omega

private theorem intListSize_field (xs : List Int) (x : Int) (present : x ∈ xs) :
    intBits x ≤ intListSize xs := by
  induction xs with
  | nil => cases present
  | cons y ys ih =>
    rw [intListSize]
    rcases List.mem_cons.mp present with rfl | rest
    · omega
    · have h := ih rest
      omega

private theorem intListSize_bound (xs : List Int) (width : Nat) (bounded : ∀ x ∈ xs, intBits x ≤ width) :
    intListSize xs ≤ 1 + xs.length * (2+width) := by
  induction xs with
  | nil => simp [intListSize]
  | cons x xs ih =>
    have head := bounded x (List.mem_cons_self ..)
    have tail := ih (fun t h => bounded t (List.mem_cons_of_mem _ h))
    rw [intListSize, List.length_cons,Nat.add_mul,Nat.one_mul]
    omega

private theorem gateList_size (gates : List Gate) :
    gates.length ≤ (certifiedScaledEvaluation_graph.sourceFold.type3.value gates).size := by
  induction gates with
  | nil => exact Nat.zero_le _
  | cons gate tail ih =>
    change tail.length+1 ≤ 1 + (_ + ((certifiedScaledEvaluation_graph.sourceFold.type3.value tail).size + 0))
    omega

private theorem intBits_magnitude (value : Int) (bound : Nat) (small : value.natAbs ≤ bound) :
    intBits value ≤ natBits bound + 1 := by
  have shape : intBits value = natBits value.natAbs + 1 := by
    cases value with
    | ofNat n =>
      change (BinaryInt.ofNat (BinaryNat.ofNat n)).bitLength = _
      rw [BinaryInt.ofNat_length]
      rfl
    | negSucc n =>
      have identity : (Int.negSucc n) = -Int.ofNat (n+1) := rfl
      have absPos : (Int.ofNat (n+1)).natAbs = n+1 := rfl
      rw [identity, Int.natAbs_neg, absPos]
      have encoded : BinaryInt.ofInt (-Int.ofNat (n+1)) = (BinaryInt.ofInt (Int.ofNat (n+1))).neg :=
        BinaryInt.toInt_injective (by simp)
      unfold intBits
      rw [encoded, BinaryInt.neg_length]
      change (BinaryInt.ofNat (BinaryNat.ofNat (n+1))).bitLength = _
      rw [BinaryInt.ofNat_length]
      rfl
  have magnitude : natBits value.natAbs ≤ natBits bound :=
    BinaryNat.bitLength_mono (by simpa only [BinaryNat.toNat_ofNat] using small)
  rw [shape]
  exact Nat.add_le_add_right magnitude _

private theorem symmetricResidue_magnitude (modulus : Nat) (value : Int) :
    (LinearSystem.symmetricResidue modulus value).natAbs ≤ modulus := by
  let m : Int := Int.ofNat (modulus+1)
  let r := value % m
  have pos : 0 < m := by simp [m]
  have lo : 0 ≤ r := Int.emod_nonneg _ pos.ne'
  have hi : r < m := Int.emod_lt_of_pos _ pos
  have mEq : m = (modulus : Int)+1 := by
    change (↑(modulus+1) : Int) = _
    exact Int.natCast_add modulus 1
  change (if 2*r ≤ m then r else r-m).natAbs ≤ modulus
  split
  · have absolute : (r.natAbs : Int) = r := Int.natAbs_of_nonneg lo
    omega
  · rename_i high
    have negative : r-m ≤ 0 := by omega
    have absolute : ((r-m).natAbs : Int) = -(r-m) := Int.ofNat_natAbs_of_nonpos negative
    omega

abbrev ScaledFoldState := List Rational × Nat × Nat × List Int × List Gate

private theorem arithmeticFold_inputAcc (input : ScaledFoldState) :
    intListSize input.2.2.2.1 ≤ arithmeticFold.inputSize input := by
  rw [← intListSize_encoded]
  change _ ≤ (certifiedScaledEvaluation_graph.sourceFold.type8.value input.1).size +
    (_ + (_ + (arithmeticFold.accumulatorSize input.2.2.2.1 + (_ + 0))))
  omega

private theorem arithmeticFold_inputGates (input : ScaledFoldState) :
    input.2.2.2.2.length ≤ arithmeticFold.inputSize input := by
  have h := gateList_size input.2.2.2.2
  change _ ≤ (certifiedScaledEvaluation_graph.sourceFold.type8.value input.1).size +
    (_ + (_ + (arithmeticFold.accumulatorSize input.2.2.2.1 +
    ((certifiedScaledEvaluation_graph.sourceFold.type3.value input.2.2.2.2).size + 0))))
  omega

private def arithmeticInvariant (input state : ScaledFoldState) : Prop :=
  state.2.2.1 = input.2.2.1 ∧
  state.2.2.2.1.length + state.2.2.2.2.length ≤ input.2.2.2.1.length + input.2.2.2.2.length ∧
  ∀ x ∈ state.2.2.2.1, intBits x ≤ arithmeticFold.inputSize input + 1

private theorem arithmeticCapacity : SourceFold.Budget arithmeticFold_fold arithmeticFold arithmeticInvariant ⟨8,2⟩ := by
  constructor
  · intro input
    refine ⟨rfl, le_rfl, fun value present => ?_⟩
    exact (intListSize_field _ _ present).trans ((arithmeticFold_inputAcc input).trans (Nat.le_succ _))
  · intro input state head tail good remaining
    have same : state.2.2.2.2 = head :: tail := remaining
    change state.2.2.1 = input.2.2.1 ∧
      (scaledTraceTick state.1 state.2.1 state.2.2.1 state.2.2.2.1 head).length + tail.length ≤ _ ∧
      ∀ x ∈ scaledTraceTick state.1 state.2.1 state.2.2.1 state.2.2.2.1 head, _
    refine ⟨good.1, ?_, ?_⟩
    · have old := good.2.1
      rw [same,List.length_cons] at old
      simp only [scaledTraceTick, List.length_append, List.length_cons, List.length_nil]
      omega
    · intro x present
      simp only [scaledTraceTick, List.mem_append, List.mem_singleton] at present
      rcases present with old | rfl
      · exact good.2.2 _ old
      · let raw := head.step state.1 (scaledValues state.2.1 state.2.2.2.1)
        let num := raw.numerator * Int.ofNat state.2.1 / Int.ofNat raw.denominator
        have hBound := intBits_magnitude (LinearSystem.symmetricResidue state.2.2.1 num)
          state.2.2.1 (symmetricResidue_magnitude state.2.2.1 num)
        have modSize : natBits state.2.2.1 ≤ arithmeticFold.inputSize input := by
          rw [good.1]
          exact arithmeticFold_arg3_bits_le input
        exact hBound.trans (Nat.add_le_add_right modSize _)
  · intro input state good
    let N := arithmeticFold.inputSize input
    change arithmeticFold.accumulatorSize state.2.2.2.1 ≤ 8*(N+1)^2
    rw [intListSize_encoded]
    have length := good.2.1
    have initial := (intListSize_length input.2.2.2.1).trans (arithmeticFold_inputAcc input)
    have gates := arithmeticFold_inputGates input
    have count : state.2.2.2.1.length ≤ 2*(N+1) := by
      change input.2.2.2.1.length ≤ N at initial
      change input.2.2.2.2.length ≤ N at gates
      omega
    have width : 2+(N+1) ≤ 3*(N+1) := by omega
    have stateCap := intListSize_bound _ (N+1) good.2.2
    have product := Nat.mul_le_mul count width
    rw [show (2*(N+1))*(3*(N+1)) = 6*(N+1)^2 by ring] at product
    have positive := Nat.one_le_pow 2 (N+1) (Nat.succ_pos N)
    omega

ptime_source_fold_bound evaluateScaled using arithmeticCapacity
ptime_compile evaluateScaled as certifiedScaledEvaluation

end TFNP.RationalCircuit
