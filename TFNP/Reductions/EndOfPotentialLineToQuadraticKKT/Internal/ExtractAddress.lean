import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.BitExtraction

/-!
# A clipped circuit for the binary digits of a safe address

Each digit occupies two gates, for the bit test and the next
remainder. At safe inputs all digit wires are exact. The subsequent
Boolean lookup can therefore read them despite the perturbations.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic

def addressGates (gain bias : Rational) : List Unit → Nat → Nat → List AffineGate
  | [], _, _ => []
  | _ :: slots, input, base =>
    bitTestGate input gain bias :: remainderGate input base ::
      addressGates gain bias slots (base+1) (base+2)

def addressWires (slots : List Unit) (base : Nat) : List Nat :=
  (List.range' 0 slots.length).map fun i => base+2*i

noncomputable def addressBits : List Unit → Rat → Bits
  | [], _ => []
  | _ :: slots, x => leadingBit x :: addressBits slots (leadingRemainder x)

noncomputable def AddressMargin (margin : Rat) : List Unit → Rat → Prop
  | [], _ => True
  | _ :: slots, x => margin ≤ |x-1/2| ∧ AddressMargin margin slots (leadingRemainder x)

noncomputable def extractionError (initial noise : Rat) (n : Nat) : Rat :=
  2^n*(initial+noise)-noise

theorem extractionError_zero (initial noise : Rat) : extractionError initial noise 0 = initial := by
  simp [extractionError]

theorem extractionError_succ (initial noise : Rat) (n : Nat) :
    extractionError (2*initial+noise) noise n = extractionError initial noise (n+1) := by
  unfold extractionError
  rw [pow_succ]
  ring

theorem runClipped_before (gs : List (AffineGate × Rat)) (base wire : Nat) (y : Nat → Rat)
    (earlier : wire < base) : runClipped gs base y wire = y wire := by
  induction gs generalizing base y with
  | nil => rfl
  | cons s ss ih =>
    rcases s with ⟨g,offset⟩
    rw [runClipped,ih (base+1) _ (by omega),enterValue,Function.update_of_ne earlier.ne]

theorem addressWires_cons (slots : List Unit) (base : Nat) (head : Unit) :
    addressWires (head::slots) base = base :: addressWires slots (base+2) := by
  simp only [addressWires,List.length_cons,List.range'_succ,List.map_cons,Nat.mul_zero,Nat.add_zero]
  rw [List.range'_succ_left]
  simp only [List.map_map,Function.comp_def]
  apply congrArg (List.cons base)
  apply List.map_congr_left
  intro j _
  omega

theorem addressGates_correct (slots : List Unit) (gain bias : Rational) (input base : Nat)
    (earlier : input < base) (y : Nat → Rat) (ideal error noise margin : Rat)
    (lo : 0 ≤ ideal) (hi : ideal ≤ 1) (close : |y input-ideal| ≤ error)
    (safe : AddressMargin margin slots ideal) (gainNonneg : 0 ≤ gain.toRat)
    (biasEq : bias.toRat = -(gain.toRat/2))
    (separates : ∀ i < slots.length,
      1+noise ≤ gain.toRat*(margin-extractionError error noise i))
    (gs : List (AffineGate × Rat)) (gatesEq : gs.map Prod.fst = addressGates gain bias slots input base)
    (bounded : ∀ g ∈ gs, |g.2| ≤ noise) :
    (addressWires slots base).map (runClipped gs base y) = (addressBits slots ideal).map bit := by
  induction slots generalizing input base y ideal error gs with
  | nil => rfl
  | cons head slots ih =>
    cases gs with
    | nil => simp [addressGates] at gatesEq
    | cons first rest =>
      cases rest with
      | nil => simp [addressGates] at gatesEq
      | cons second gs =>
        obtain ⟨test,remain,tail⟩ := by simpa only [addressGates,List.map_cons,List.cons.injEq] using gatesEq
        have testBound := bounded first List.mem_cons_self
        have remainderBound := bounded second (List.mem_cons_of_mem _ List.mem_cons_self)
        let z := enterValue first.1 first.2 base y
        let z' := enterValue second.1 second.2 (base+1) z
        have cut : z base = bit (leadingBit ideal) := by
          dsimp only [z]
          rw [enterValue,Function.update_self,test]
          apply bitTestGate_exact input gain bias y ideal error margin first.2 noise gainNonneg biasEq close
            safe.1 testBound
          simpa only [extractionError_zero] using separates 0 (by simp)
        have unchanged : z input = y input := by simp [z,enterValue,Function.update_of_ne earlier.ne]
        have next : |z' (base+1)-leadingRemainder ideal| ≤ 2*error+noise := by
          dsimp only [z']
          rw [enterValue,Function.update_self,remain]
          exact remainderGate_error input base z ideal error second.2 noise lo hi cut
            (by simpa only [unchanged] using close) remainderBound
        have saved : z' base = bit (leadingBit ideal) := by
          simpa only [z',enterValue,Function.update_of_ne (Nat.ne_of_lt (Nat.lt_succ_self base))] using cut
        have remaining : ∀ i < slots.length,
            1+noise ≤ gain.toRat*(margin-extractionError (2*error+noise) noise i) := by
          intro i inside
          rw [extractionError_succ]
          exact separates (i+1) (by simpa using inside)
        obtain ⟨nextLo,nextHi⟩ := leadingRemainder_in_unit ideal lo hi
        have suffix := ih (base+1) (base+2) (by omega) z' (leadingRemainder ideal) (2*error+noise)
          nextLo nextHi next safe.2 remaining gs tail
          (fun g hg => bounded g (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hg)))
        rw [addressWires_cons]
        simp only [List.map_cons,addressBits,runClipped]
        rw [runClipped_before gs (base+1+1) base z' (by omega),saved]
        exact congrArg (List.cons (bit (leadingBit ideal))) suffix

end TFNP.QuadraticKKT.Backpropagation
