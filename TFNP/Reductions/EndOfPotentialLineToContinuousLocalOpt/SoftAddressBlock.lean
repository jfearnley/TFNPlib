import TFNP.Data.Circuit.RationalTrace.Blocks
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridProbes

/-! # Arithmetic gates for a shifted address probe -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

structure ProbeRails where
  zero : Nat
  one : Nat
  margin : Nat
  reciprocal : Nat

def ProbeRails.Before (rails : ProbeRails) (base : Nat) : Prop :=
  rails.zero < base ∧ rails.one < base ∧ rails.margin < base ∧ rails.reciprocal < base

def ProbeRails.Reads (rails : ProbeRails) (values : Nat → Rat) (margin : Rat) : Prop :=
  values rails.zero = 0 ∧ values rails.one = 1 ∧
    values rails.margin = margin ∧ values rails.reciprocal = 1/margin

def probeDigitGates (rails : ProbeRails) (base current cut : Nat) : List Gate :=
  [.constant ⟨cut,1⟩,.sub current base,.add (base+1) rails.margin,.mul (base+2) rails.reciprocal,
    .max rails.zero (base+3),.min rails.one (base+4),.mul base (base+5),.sub current (base+6)]

def probeDigitsGates (rails : ProbeRails) (base current : Nat) : List Nat → List Gate
  | [] => []
  | cut :: cuts => probeDigitGates rails base current cut ++ probeDigitsGates rails (base+8) (base+7) cuts

def probeDigitsPins (base : Nat) : Nat → List Nat
  | 0 => []
  | width+1 => (base+5) :: probeDigitsPins (base+8) width

def probeCuts : Nat → List Nat
  | 0 => []
  | width+1 => 2^width :: probeCuts width

@[simp] theorem probeCuts_length (width : Nat) : (probeCuts width).length = width := by
  induction width with
  | zero => rfl
  | succ width ih => simp only [probeCuts,List.length_cons,ih]

theorem probeDigitsGates_length (rails : ProbeRails) (base current : Nat) (cuts : List Nat) :
    (probeDigitsGates rails base current cuts).length = 8*cuts.length := by
  induction cuts generalizing base current with
  | nil => rfl
  | cons cut cuts ih =>
    simp only [probeDigitsGates,List.length_append,show (probeDigitGates rails base current cut).length = 8 from rfl,
      List.length_cons,Nat.mul_succ,ih,Nat.add_comm]

private theorem digitGate_valid (rails : ProbeRails) (ports base current cut : Nat)
    (before : current < base) (ready : rails.Before base) :
    validGates ports base (probeDigitGates rails base current cut) = true := by
  have constant : (⟨(cut : ℤ),1⟩ : Rational).valid = true := by
    exact (Rational.valid_iff _).mpr ⟨by change 0 < 1; decide,by simp⟩
  obtain ⟨zero,one,margin,reciprocal⟩ := ready
  simp only [probeDigitGates,validGates,Gate.ready,constant,Bool.and_eq_true_iff,Bool.and_true,Bool.true_and,
    decide_eq_true_eq]
  omega

theorem probeDigitsGates_valid (rails : ProbeRails) (ports base current : Nat) (cuts : List Nat)
    (before : current < base) (ready : rails.Before base) :
    validGates ports base (probeDigitsGates rails base current cuts) = true := by
  induction cuts generalizing base current with
  | nil => rfl
  | cons cut rest ih =>
    have next : rails.Before (base+8) := by
      obtain ⟨zero,one,margin,reciprocal⟩ := ready
      exact ⟨by omega,by omega,by omega,by omega⟩
    simp only [probeDigitsGates,validGates_append,digitGate_valid rails ports base current cut before ready,
      show (probeDigitGates rails base current cut).length = 8 from rfl,Bool.true_and]
    exact ih (base+8) (base+7) (by omega) next

theorem probeDigitsPins_bounded (base width : Nat) :
    ∀ i ∈ probeDigitsPins base width, i < base+8*width := by
  induction width generalizing base with
  | zero => simp [probeDigitsPins]
  | succ width ih =>
    intro i h
    rcases List.mem_cons.mp h with rfl | tail
    · rw [Nat.mul_succ]
      omega
    · have past := ih (base+8) i tail
      rw [Nat.mul_succ]
      omega

private theorem digitGate_evaluated {ports values : Nat → Rat} (rails : ProbeRails) (base current cut : Nat)
    (margin : Rat) (reads : rails.Reads values margin)
    (steps : Evaluated ports values base (probeDigitGates rails base current cut)) :
    values (base+5) = addressBit margin (values current) cut ∧
    values (base+7) = values current-(cut : ℚ)*values (base+5) := by
  have lit : values base = (⟨(cut : ℤ),1⟩ : Rational).toRat := steps 0 (by change 0 < 8; decide)
  have cutVal : values base = (cut : ℚ) := by rw [lit,Rational.toRat_eq_div]; simp
  have diff : values (base+1) = values current-values base := steps 1 (by change 1 < 8; decide)
  have shifted : values (base+2) = values (base+1)+values rails.margin := steps 2 (by change 2 < 8; decide)
  have scaled : values (base+3) = values (base+2)*values rails.reciprocal := steps 3 (by change 3 < 8; decide)
  have low : values (base+4) = max (values rails.zero) (values (base+3)) := steps 4 (by change 4 < 8; decide)
  have bit : values (base+5) = min (values rails.one) (values (base+4)) := steps 5 (by change 5 < 8; decide)
  have contribution : values (base+6) = values base*values (base+5) := steps 6 (by change 6 < 8; decide)
  have next : values (base+7) = values current-values (base+6) := steps 7 (by change 7 < 8; decide)
  obtain ⟨zero,one,marginVal,inv⟩ := reads
  constructor
  · rw [bit,low,scaled,shifted,diff,cutVal,zero,one,marginVal,inv,addressBit,mul_one_div]
  · rw [next,contribution,cutVal]

theorem probeDigits_evaluated {ports values : Nat → Rat} (rails : ProbeRails) (base current width : Nat)
    (margin : Rat) (reads : rails.Reads values margin)
    (steps : Evaluated ports values base (probeDigitsGates rails base current (probeCuts width))) :
    (probeDigitsPins base width).map values = softAddress margin width (values current) := by
  induction width generalizing base current with
  | zero => rfl
  | succ width ih =>
    change Evaluated ports values base
      (probeDigitGates rails base current (2^width) ++ probeDigitsGates rails (base+8) (base+7) (probeCuts width)) at steps
    obtain ⟨one,remaining⟩ := steps.append
    obtain ⟨head,next⟩ := digitGate_evaluated rails base current (2^width) margin reads one
    have tail := ih (base+8) (base+7) remaining
    simp only [probeDigitsPins,softAddress,List.map_cons,head,tail,next]

end TFNP.MeteredSubdivision
