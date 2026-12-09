import TFNP.Data.Circuit.RationalTrace.Blocks
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddresses

/-! # Recover the rational address from a probe's Boolean wires -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def decodeAddressGates (base initial : Nat) : List Nat → List Gate
  | [] => []
  | pin :: pins => .add initial initial :: .add base pin :: decodeAddressGates (base+2) (base+1) pins

def decodeAddressOutput (base initial count : Nat) : Nat :=
  if count = 0 then initial else base+2*count-1

theorem decodeAddressGates_length (base initial : Nat) (pins : List Nat) :
    (decodeAddressGates base initial pins).length = 2*pins.length := by
  induction pins generalizing base initial with
  | nil => rfl
  | cons pin pins ih =>
    simp only [decodeAddressGates,List.length_cons,ih,Nat.mul_succ]

theorem decodeAddressOutput_bound (base initial count : Nat) (earlier : initial < base) :
    decodeAddressOutput base initial count < base+2*count := by
  unfold decodeAddressOutput
  split <;> omega

theorem decodeAddressGates_valid (ports base initial : Nat) (pins : List Nat)
    (initialReady : initial < base) (pinReady : ∀ i ∈ pins, i < base) :
    validGates ports base (decodeAddressGates base initial pins) = true := by
  induction pins generalizing base initial with
  | nil => rfl
  | cons pin pins ih =>
    have ready : pin < base := pinReady pin (List.mem_cons_self ..)
    simp only [decodeAddressGates,validGates,Gate.ready,Bool.and_eq_true_iff,decide_eq_true_eq]
    exact ⟨⟨initialReady,initialReady⟩,⟨by omega,by omega⟩,
      ih (base+2) (base+1) (by omega) (fun i h => (pinReady i (List.mem_cons_of_mem _ h)).trans (by omega))⟩

private def rationalProbeStep (prior digit : ℚ) : ℚ := 2*prior+digit

theorem decodeAddressGates_evaluated {ports values : Nat → ℚ} (base initial : Nat) (pins : List Nat)
    (steps : Evaluated ports values base (decodeAddressGates base initial pins)) :
    values (decodeAddressOutput base initial pins.length) = (pins.map values).foldl rationalProbeStep (values initial) := by
  induction pins generalizing base initial with
  | nil => rfl
  | cons pin rest ih =>
    change Evaluated ports values base
      ([.add initial initial,.add base pin] ++ decodeAddressGates (base+2) (base+1) rest) at steps
    obtain ⟨first,restSteps⟩ := steps.append
    have twice : values base = values initial+values initial := first 0 (by change 0 < 2; decide)
    have append : values (base+1) = values base+values pin := first 1 (by change 1 < 2; decide)
    have nextIndex : decodeAddressOutput base initial (rest.length+1) = decodeAddressOutput (base+2) (base+1) rest.length := by
      unfold decodeAddressOutput
      split
      · omega
      · split <;> omega
    simp only [List.length_cons,List.map_cons,List.foldl_cons,nextIndex,rationalProbeStep,two_mul]
    rw [ih (base+2) (base+1) restSteps,append,twice]

theorem probeBits_integer (bits : Bits) (initial : Nat) :
    (bits.map fun b => if b then (1 : ℚ) else 0).foldl rationalProbeStep (initial : ℚ) =
      ((bits.foldl LocalOpt.unsignedStep initial : Nat) : ℚ) := by
  induction bits generalizing initial with
  | nil => rfl
  | cons h rest ih =>
    simp only [List.map_cons,List.foldl_cons,rationalProbeStep]
    have matchStep : 2*(initial : ℚ)+(if h then (1 : ℚ) else 0) = (LocalOpt.unsignedStep initial h : ℚ) := by
      cases h <;> simp [LocalOpt.unsignedStep]
    rw [matchStep,ih]

theorem decodeAddressGates_on_bits {ports values : Nat → ℚ} (base initial : Nat) (pins : List Nat) (bits : Bits)
    (zeros : values initial = 0) (encode : pins.map values = bits.map fun b => if b then (1 : ℚ) else 0)
    (steps : Evaluated ports values base (decodeAddressGates base initial pins)) :
    values (decodeAddressOutput base initial pins.length) = (fromProbeBits bits : ℚ) := by
  rw [decodeAddressGates_evaluated base initial pins steps,encode,zeros]
  exact probeBits_integer bits 0

end TFNP.MeteredSubdivision
