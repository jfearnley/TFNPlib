import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeInputEvaluation
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.AddressMargin

/-! # Correct dyadic addressing at a safe probe -/

namespace TFNP.QuadraticKKT.Backpropagation

open Mesa BooleanArithmetic MeteredSubdivision

private theorem separatesProbeBits (slots : List Unit) (count : Nat)
    (width : count = 2^slots.length) (noise : Rat)
    (nonneg : 0 ≤ noise) (small : (4096*(count : Rat)^2)*noise ≤ 1)
    (i : Nat) (inside : i < slots.length) :
    1+noise ≤ (4096*(count : Rat))*(1/(512*(count : Rat))-extractionError (2*noise) noise i) := by
  have cPos : (0 : Rat) < count := by rw [width]; positivity
  have cOne : (1 : Rat) ≤ count := by exact_mod_cast (show 1 ≤ count by rw [width]; exact Nat.two_pow_pos _)
  have powers : (2 : Rat)^i ≤ count := by
    rw [width,Nat.cast_pow,Nat.cast_ofNat]
    exact pow_le_pow_right₀ (by norm_num) inside.le
  have acc : extractionError (2*noise) noise i ≤ 3*(count : Rat)*noise := by
    unfold extractionError
    have bound := mul_le_mul_of_nonneg_right powers (show 0 ≤ 2*noise+noise by positivity)
    linarith only [bound,nonneg,show (count : Rat)*(2*noise+noise) = 3*(count : Rat)*noise by ring]
  have amp := mul_le_mul_of_nonneg_left acc (by positivity : (0 : Rat) ≤ 4096*count)
  have ampMax : 4096*(count : Rat)*extractionError (2*noise) noise i ≤ 3 := by
    nlinarith only [amp,small]
  have noiseSmall : noise ≤ 1 := by
    have ge : (1 : Rat) ≤ 4096*(count : Rat)^2 := by nlinarith only [cOne,sq_nonneg ((count : Rat)-1)]
    have le := mul_le_mul_of_nonneg_right ge nonneg
    linarith only [le,small]
  have eq : 4096*(count : Rat)*(1/(512*(count : Rat))) = 8 := by field_simp; norm_num
  rw [mul_sub,eq]
  linarith only [ampMax,noiseSmall]

theorem probeAddressGates_correct (slots : List Unit) (input base count : Nat)
    (width : count = 2^slots.length) (parity : Bool) (probe : Probe) (x : Nat → Rat) (noise : Rat)
    (earlier : input < base) (inBox : 0 ≤ x input ∧ x input ≤ 1)
    (nonneg : 0 ≤ noise) (small : (4096*(count : Rat)^2)*noise ≤ 1)
    (safe : ProbeSafe count parity probe (((2*count-1 : Nat) : Rat)*x input))
    (gs : List (AffineGate × Rat)) (shape : gs.map Prod.fst = probeAddressGates input base count parity probe.val slots)
    (bounded : ∀ g ∈ gs, |g.2| ≤ noise) :
    (probeAddressWires slots base).map (runClipped gs base x) =
      (gridAddress slots.length (probeBucket count parity probe (((2*count-1 : Nat) : Rat)*x input))).map bit := by
  let inputGates := gs.take 2
  let suffix := gs.drop 2
  let u := ((2*count-1 : Nat) : Rat)*x input
  let ideal := shiftedAddress count parity probe u/(2*(count : Rat))
  let margin := 1/(512*(count : Rat))
  let k := probeBucket count parity probe u
  let frac := probeFraction count parity probe u
  let gain : Rational := ⟨4096*(count : Int),1⟩
  let bias : Rational := ⟨-(4096*(count : Int)),2⟩
  let y := runClipped inputGates base x
  have countPos : 0 < count := by rw [width]; positivity
  have cPos : (0 : Rat) < count := by exact_mod_cast countPos
  have prefixShape : inputGates.map Prod.fst = probeInputGates input base count parity probe.val := by
    dsimp only [inputGates]
    rw [List.map_take,shape,probeAddressGates]
    exact List.take_left' rfl
  have fullLength : 2 ≤ gs.length := by
    have h := congrArg List.length shape
    simp only [List.length_map,probeAddressGates,List.length_append] at h
    rw [show (probeInputGates input base count parity probe.val).length = 2 from rfl] at h
    omega
  have prefixLength : inputGates.length = 2 := by simp [inputGates,List.length_take,Nat.min_eq_left fullLength]
  have suffixShape : suffix.map Prod.fst = addressGates gain bias slots (base+1) (base+2) := by
    dsimp only [suffix]
    rw [List.map_drop,shape,probeAddressGates]
    exact List.drop_left' rfl
  have inputReady : CircuitReady base (inputGates.map Prod.fst) := by
    rw [prefixShape]
    change (input < base ∧ 0 < base ∧ 0 < 2*count ∧ 0 < 1 ∧ 0 < (32*count)*(64*count)) ∧
      (base < base+1 ∧ 0 < base+1 ∧ 0 < 1 ∧ 0 < 1 ∧ 0 < 32*count) ∧ True
    exact ⟨⟨earlier,by omega,by positivity,by decide,by positivity⟩,
      ⟨by omega,by omega,by decide,by decide,by positivity⟩,trivial⟩
  have xEq : y input = x input := runClipped_before inputGates base input x earlier
  have constraints := runClipped_values inputGates base x inputReady
  let offset := fun j => (inputGates[j-base]?.map Prod.snd).getD 0
  have steps : GateEquations y offset base (probeInputGates input base count parity probe.val) := by
    rw [← prefixShape]
    exact GateEquations.attach constraints
  have offsetBound (i : Nat) : |offset i| ≤ noise := by
    dsimp only [offset]
    cases eq : inputGates[i-base]? with
    | none => simpa only [Option.map_none,Option.getD_none,abs_zero] using nonneg
    | some g =>
      have member : g ∈ inputGates := List.mem_of_getElem? eq
      simpa only [Option.map_some,Option.getD_some] using bounded g (List.mem_of_mem_take member)
  have err := probeInputGates_error y offset input base count parity probe noise countPos
    (by simpa only [xEq] using inBox) steps (offsetBound base) (offsetBound (base+1))
  rw [xEq] at err
  have range := shiftedAddress_range count countPos parity probe u (mul_nonneg (Nat.cast_nonneg _) inBox.1)
  have idealRange : 0 ≤ ideal ∧ ideal ≤ 1 :=
    ⟨div_nonneg range.1 (by positivity),(div_le_one (by positivity)).mpr range.2.le⟩
  have fits : k < 2^slots.length := by
    rw [← width]
    exact probeBucket_fits count countPos parity probe u (mul_nonneg (Nat.cast_nonneg _) inBox.1)
  have scale : margin*(↑((2 : Nat)^slots.length) : Rat) = 1/512 := by rw [← width]; dsimp only [margin]; field_simp
  have representation : ((k : Rat)+frac)/(↑((2 : Nat)^slots.length) : Rat) = ideal := by
    rw [← width]
    dsimp only [frac,ideal,Mesa.probeFraction,k]
    ring
  obtain ⟨away,bits⟩ := addressBits_of_dyadic_cell slots k frac margin fits (by dsimp only [margin]; positivity)
    (by rw [scale]; exact safe.1) (by rw [scale]; have h := safe.2; change frac ≤ _ at h; linarith only [h])
  rw [representation] at away bits
  have gainEq : gain.toRat = 4096*(count : Rat) := by
    simp only [gain,Rational.toRat_eq_div,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_one,div_one]
  have biasEq : bias.toRat = -(gain.toRat/2) := by
    rw [gainEq]
    simp only [bias,Rational.toRat_eq_div,Int.cast_neg,Int.cast_mul,Int.cast_ofNat,Int.cast_natCast,Nat.cast_ofNat,neg_div]
  have exactBits := addressGates_correct slots gain bias (base+1) (base+2) (by omega) y ideal (2*noise) noise margin
    idealRange.1 idealRange.2 err away (by rw [gainEq]; positivity) biasEq
    (by simpa only [gainEq,margin] using separatesProbeBits slots count width noise nonneg small)
    suffix suffixShape (fun g present => bounded g (List.mem_of_mem_drop present))
  have runEq : runClipped gs base x = runClipped suffix (base+2) y := by
    conv => lhs; rw [← List.take_append_drop 2 gs]
    rw [runClipped_append]
    change runClipped suffix (base+inputGates.length) y = _
    rw [prefixLength]
  rw [runEq,probeAddressWires,exactBits,bits]

end TFNP.QuadraticKKT.Backpropagation
