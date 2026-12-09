import TFNP.Data.Circuit.RationalTrace.WeightBlocks
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeDecodeBlock
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.SoftAddressBlock

/-! # The binary address computation adds at most two units of weight per digit -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def WordWeights (weights : Nat → Nat) (base length cap : Nat) : Prop :=
  ∀ i < length, weights (base+i) ≤ cap

theorem WordWeights.read {weights : Nat → Nat} {base length cap wire : Nat}
    (bound : WordWeights weights base length cap) (starts : base ≤ wire) (ends : wire < base+length) :
    weights wire ≤ cap := by
  have near : wire-base < length := by omega
  simpa only [Nat.add_sub_of_le starts] using bound (wire-base) near

theorem WordWeights.mono {weights : Nat → Nat} {base length a b : Nat}
    (bound : WordWeights weights base length a) (larger : a ≤ b) : WordWeights weights base length b :=
  fun i hi => (bound i hi).trans larger

theorem WordWeights.append {weights : Nat → Nat} {base first rest cap : Nat}
    (left : WordWeights weights base first cap) (right : WordWeights weights (base+first) rest cap) :
    WordWeights weights base (first+rest) cap := by
  intro i hi
  by_cases early : i < first
  · exact left i early
  · exact right.read (wire := base+i) (by omega) (by omega)

private theorem probeDigitWeights (weights : Nat → Nat) (rails : ProbeRails) (base current cut cap : Nat)
    (capPos : 1 ≤ cap) (currentBound : weights current ≤ cap)
    (railBounds : weights rails.zero ≤ 1 ∧ weights rails.one ≤ 1 ∧
      weights rails.margin ≤ 1 ∧ weights rails.reciprocal ≤ 1)
    (steps : Weighted weights base (probeDigitGates rails base current cut)) :
    WordWeights weights base 8 (cap+2) := by
  have threshold : weights base = 1 := steps 0 (by change 0 < 8; decide)
  have shift : weights (base+1) = max (weights current) (weights base) := steps 1 (by change 1 < 8; decide)
  have margin : weights (base+2) = max (weights (base+1)) (weights rails.margin) := steps 2 (by change 2 < 8; decide)
  have divide : weights (base+3) = weights (base+2)+weights rails.reciprocal := steps 3 (by change 3 < 8; decide)
  have clipLo : weights (base+4) = max (weights rails.zero) (weights (base+3)) := steps 4 (by change 4 < 8; decide)
  have clipUp : weights (base+5) = max (weights rails.one) (weights (base+4)) := steps 5 (by change 5 < 8; decide)
  have scale : weights (base+6) = weights base+weights (base+5) := steps 6 (by change 6 < 8; decide)
  have remain : weights (base+7) = max (weights current) (weights (base+6)) := steps 7 (by change 7 < 8; decide)
  obtain ⟨rZero,rOne,rMargin,rReciprocal⟩ := railBounds
  have b0 : weights base ≤ cap := by omega
  have b1 : weights (base+1) ≤ cap := shift ▸ max_le currentBound b0
  have b2 : weights (base+2) ≤ cap := margin ▸ max_le b1 (rMargin.trans capPos)
  have b3 : weights (base+3) ≤ cap+1 := by omega
  have b4 : weights (base+4) ≤ cap+1 := clipLo ▸ max_le (by omega) b3
  have b5 : weights (base+5) ≤ cap+1 := clipUp ▸ max_le (by omega) b4
  have b6 : weights (base+6) ≤ cap+2 := by omega
  have b7 : weights (base+7) ≤ cap+2 := remain ▸ max_le (by omega) b6
  intro k near
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · simpa only [Nat.add_zero] using b0.trans (Nat.le_add_right ..)
  · exact b1.trans (Nat.le_add_right ..)
  · exact b2.trans (Nat.le_add_right ..)
  · exact b3.trans (Nat.le_succ _)
  · exact b4.trans (Nat.le_succ _)
  · exact b5.trans (Nat.le_succ _)
  · exact b6
  · exact b7

theorem probeDigitsWeights (weights : Nat → Nat) (rails : ProbeRails) (base current cap : Nat) (cuts : List Nat)
    (capPos : 1 ≤ cap) (currentBound : weights current ≤ cap)
    (railBounds : weights rails.zero ≤ 1 ∧ weights rails.one ≤ 1 ∧
      weights rails.margin ≤ 1 ∧ weights rails.reciprocal ≤ 1)
    (steps : Weighted weights base (probeDigitsGates rails base current cuts)) :
    WordWeights weights base (8*cuts.length) (cap+2*cuts.length) := by
  induction cuts generalizing base current cap with
  | nil =>
    intro i hi
    simp at hi
  | cons cut cuts ih =>
    unfold probeDigitsGates at steps
    obtain ⟨first,rest⟩ := steps.append
    have localBound := probeDigitWeights weights rails base current cut cap capPos currentBound railBounds first
    have remaining := ih (base+8) (base+7) (cap+2) (by omega) (localBound 7 (by decide)) rest
    intro i hi
    by_cases localIndex : i < 8
    · exact (localBound i localIndex).trans (by simp only [List.length_cons,Nat.mul_succ]; omega)
    · have near : i-8 < 8*cuts.length := by simp only [List.length_cons,Nat.mul_succ] at hi; omega
      have bound := remaining (i-8) near
      rw [show base+8+(i-8) = base+i by omega] at bound
      exact bound.trans (by simp only [List.length_cons,Nat.mul_succ]; omega)

theorem probeDigitsPins_atLeast (base width : Nat) : ∀ i ∈ probeDigitsPins base width, base ≤ i := by
  induction width generalizing base with
  | zero => simp [probeDigitsPins]
  | succ width ih =>
    intro i present
    rcases List.mem_cons.mp present with rfl | rest
    · omega
    · exact (Nat.le_add_right ..).trans (ih (base+8) i rest)

theorem decodeAddressWeights (weights : Nat → Nat) (base initial cap : Nat) (pins : List Nat)
    (initialBound : weights initial ≤ cap) (pinBounds : ∀ i ∈ pins, weights i ≤ cap)
    (steps : Weighted weights base (decodeAddressGates base initial pins)) :
    WordWeights weights base (2*pins.length) cap ∧ weights (decodeAddressOutput base initial pins.length) ≤ cap := by
  induction pins generalizing base initial with
  | nil => exact ⟨by intro i hi; simp at hi,initialBound⟩
  | cons pin rest ih =>
    change Weighted weights base
      ([.add initial initial,.add base pin] ++ decodeAddressGates (base+2) (base+1) rest) at steps
    obtain ⟨first,after⟩ := steps.append
    have twice : weights base = max (weights initial) (weights initial) := first 0 (by change 0 < 2; decide)
    have all : weights (base+1) = max (weights base) (weights pin) := first 1 (by change 1 < 2; decide)
    have head := twice ▸ max_le initialBound initialBound
    have carried := all ▸ max_le head (pinBounds pin (List.mem_cons_self ..))
    obtain ⟨later,finished⟩ :=
      ih (base+2) (base+1) carried (fun j hj => pinBounds j (List.mem_cons_of_mem _ hj)) after
    constructor
    · intro i hi
      cases i with
      | zero => exact head
      | succ i =>
        cases i with
        | zero => exact carried
        | succ i =>
          have near : i < 2*rest.length := by simp only [List.length_cons,Nat.mul_succ] at hi; omega
          rw [show base+(i+1+1) = base+2+i by omega]
          exact later i near
    · simp only [List.length_cons]
      unfold decodeAddressOutput at finished ⊢
      split
      · omega
      · split at finished
        · rename_i empty
          rw [empty]
          exact finished
        · rwa [show base+2*(rest.length+1)-1 = base+2+2*rest.length-1 by omega]

end TFNP.MeteredSubdivision
