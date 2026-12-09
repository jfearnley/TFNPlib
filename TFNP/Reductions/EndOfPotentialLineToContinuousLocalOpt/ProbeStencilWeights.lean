import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeArithmeticValidity
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.ProbeAddressWeights

/-! # The binary color evaluator and stencil need only linear multiplication weights -/

namespace TFNP.MeteredSubdivision

open RationalCircuit

def StencilPins.Bounded (pins : StencilPins) (weights : Nat → Nat) (cap : Nat) : Prop :=
  weights pins.left ≤ cap ∧ weights pins.center ≤ cap ∧ weights pins.right ≤ cap

def StencilMatrix.Bounded (pins : StencilMatrix) (weights : Nat → Nat) (cap : Nat) : Prop :=
  pins.first.Bounded weights cap ∧ pins.middle.Bounded weights cap ∧ pins.last.Bounded weights cap

private theorem hatWeight (weights : Nat → Nat) (base zeroPin onePin coordinate address cap : Nat)
    (z : weights zeroPin ≤ cap) (o : weights onePin ≤ cap)
    (x : weights coordinate ≤ cap) (a : weights address ≤ cap)
    (steps : Weighted weights base (hatGates base zeroPin onePin coordinate address)) :
    WordWeights weights base 5 cap := by
  have s0 : weights base = max (weights coordinate) (weights address) := steps 0 (by change 0 < 5; decide)
  have s1 : weights (base+1) = max (weights zeroPin) (weights base) := steps 1 (by change 1 < 5; decide)
  have s2 : weights (base+2) = max (weights base) (weights (base+1)) := steps 2 (by change 2 < 5; decide)
  have s3 : weights (base+3) = max (weights onePin) (weights (base+2)) := steps 3 (by change 3 < 5; decide)
  have s4 : weights (base+4) = max (weights zeroPin) (weights (base+3)) := steps 4 (by change 4 < 5; decide)
  have w0 : weights base ≤ cap := s0 ▸ max_le x a
  have w1 : weights (base+1) ≤ cap := s1 ▸ max_le z w0
  have w2 : weights (base+2) ≤ cap := s2 ▸ max_le w0 w1
  have w3 : weights (base+3) ≤ cap := s3 ▸ max_le o w2
  have w4 : weights (base+4) ≤ cap := s4 ▸ max_le z w3
  intro k near
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · simpa only [Nat.add_zero] using w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4

theorem axisHatWeight (weights : Nat → Nat) (base zeroPin onePin coordinate address cap : Nat)
    (z : weights zeroPin ≤ cap) (o : weights onePin ≤ cap)
    (x : weights coordinate ≤ cap) (a : weights address ≤ cap)
    (steps : Weighted weights base (axisHatGates base zeroPin onePin coordinate address)) :
    WordWeights weights base 17 cap ∧ (hatPins base).Bounded weights cap := by
  unfold axisHatGates at steps
  obtain ⟨offsets,rest⟩ := steps.append
  obtain ⟨first,rest⟩ := rest.append
  obtain ⟨middle,last⟩ := rest.append
  have lo : weights base = max (weights address) (weights onePin) := offsets 0 (by change 0 < 2; decide)
  have hi : weights (base+1) = max (weights address) (weights onePin) := offsets 1 (by change 1 < 2; decide)
  have lowBound : weights base ≤ cap := lo ▸ max_le a o
  have highBound : weights (base+1) ≤ cap := hi ▸ max_le a o
  have left := hatWeight weights (base+2) zeroPin onePin coordinate base cap z o x lowBound first
  have center := hatWeight weights (base+7) zeroPin onePin coordinate address cap z o x a middle
  have right := hatWeight weights (base+12) zeroPin onePin coordinate (base+1) cap z o x highBound last
  refine ⟨?_,left 4 (by decide),center 4 (by decide),right 4 (by decide)⟩
  intro i inside
  by_cases near : i < 2
  · rcases (show i = 0 ∨ i = 1 by omega) with rfl | rfl
    · simpa only [Nat.add_zero] using lowBound
    · exact highBound
  by_cases near : i < 7
  · exact left.read (by omega) (by omega)
  by_cases near : i < 12
  · exact center.read (by omega) (by omega)
  · exact right.read (by omega) (by omega)

private theorem sampleWeight (weights : Nat → Nat) (base total doubleSide two cap : Nat) (offset : ℤ) (pins : ColorPins)
    (pos : 1 ≤ cap) (t : weights total ≤ cap) (s : weights doubleSide ≤ cap) (d : weights two ≤ cap)
    (codes : weights pins.high ≤ cap ∧ weights pins.east ≤ cap ∧ weights pins.west ≤ cap ∧
      weights pins.north ≤ cap ∧ weights pins.south ≤ cap)
    (steps : Weighted weights base (sampleGates base total doubleSide two offset pins)) :
    WordWeights weights base 9 (2*cap) := by
  have h0 : weights base = 1 := steps 0 (by change 0 < 9; decide)
  have h1 : weights (base+1) = max (weights total) (weights base) := steps 1 (by change 1 < 9; decide)
  have h2 : weights (base+2) = max (weights doubleSide) (weights (base+1)) := steps 2 (by change 2 < 9; decide)
  have h3 : weights (base+3) = max (weights (base+1)) (weights (base+1)) := steps 3 (by change 3 < 9; decide)
  have h4 : weights (base+4) = max (weights two) (weights (base+3)) := steps 4 (by change 4 < 9; decide)
  have h5 : weights (base+5) = weights pins.high+weights (base+4) := steps 5 (by change 5 < 9; decide)
  have h6 : weights (base+6) = max (weights (base+2)) (weights (base+5)) := steps 6 (by change 6 < 9; decide)
  have h7 : weights (base+7) = max (weights pins.east) (weights pins.west) := steps 7 (by change 7 < 9; decide)
  have h8 : weights (base+8) = max (weights pins.north) (weights pins.south) := steps 8 (by change 8 < 9; decide)
  obtain ⟨high,east,west,north,south⟩ := codes
  have w0 : weights base ≤ cap := h0 ▸ pos
  have w1 : weights (base+1) ≤ cap := h1 ▸ max_le t w0
  have w2 : weights (base+2) ≤ cap := h2 ▸ max_le s w1
  have w3 : weights (base+3) ≤ cap := h3 ▸ max_le w1 w1
  have w4 : weights (base+4) ≤ cap := h4 ▸ max_le d w3
  have w5 : weights (base+5) ≤ 2*cap := by omega
  have w6 : weights (base+6) ≤ 2*cap := h6 ▸ max_le (by omega) w5
  have w7 : weights (base+7) ≤ cap := h7 ▸ max_le east west
  have w8 : weights (base+8) ≤ cap := h8 ▸ max_le north south
  intro k near
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have h := w0.trans (show cap ≤ 2*cap by omega)
    simpa only [Nat.add_zero] using h
  · exact w1.trans (by omega)
  · exact w2.trans (by omega)
  · exact w3.trans (by omega)
  · exact w4.trans (by omega)
  · exact w5
  · exact w6
  · exact w7.trans (by omega)
  · exact w8.trans (by omega)

theorem probeSampleWeights (weights : Nat → Nat) (base total doubleSide two cap : Nat) (pins : List Nat)
    (capPos : 1 ≤ cap) (t : weights total ≤ cap) (s : weights doubleSide ≤ cap) (d : weights two ≤ cap)
    (fallback : weights 0 ≤ cap) (codes : ∀ i ∈ pins, weights i ≤ cap)
    (steps : Weighted weights base (probeSampleGates base total doubleSide two pins)) :
    WordWeights weights base 81 (2*cap) := by
  unfold probeSampleGates at steps
  rw [List.range_eq_range'] at steps
  let block := fun i => sampleGates (base+9*i) total doubleSide two
    ((probeOffsetAt i).1+(probeOffsetAt i).2) (colorPins pins i)
  have length (i : Nat) : (block i).length = 9 := rfl
  have readBit (i : Nat) : weights (pins[i]?.getD 0) ≤ cap := by
    cases h : pins[i]? with
    | none => exact fallback
    | some j => exact codes j (List.mem_of_getElem? h)
  intro k inside
  let i := k/9
  let j := k%9
  have present : i ∈ List.range' 0 9 := by rw [← List.range_eq_range']; exact List.mem_range.mpr (by dsimp only [i]; omega)
  have this := Weighted.rangeBlocks length (base := base) (first := 0)
    (by simpa only [Nat.mul_zero,Nat.add_zero] using steps) i present
  have bitBound (p : ColorPins) (is : p = colorPins pins i) :
      weights p.high ≤ cap ∧ weights p.east ≤ cap ∧ weights p.west ≤ cap ∧ weights p.north ≤ cap ∧ weights p.south ≤ cap :=
    is ▸ ⟨readBit _,readBit _,readBit _,readBit _,readBit _⟩
  have row := sampleWeight weights (base+9*i) total doubleSide two cap _ (colorPins pins i) capPos t s d
    (bitBound _ rfl) this
  rw [show base+k = base+9*i+j by dsimp only [i,j]; omega]
  exact row j (by dsimp only [j]; omega)

private theorem dotStencilWeight (weights : Nat → Nat) (base a b : Nat) (x y : StencilPins)
    (hx : x.Bounded weights a) (hy : y.Bounded weights b)
    (steps : Weighted weights base (dotStencilGates base x y)) : WordWeights weights base 5 (a+b) := by
  have s0 : weights base = weights x.left+weights y.left := steps 0 (by change 0 < 5; decide)
  have s1 : weights (base+1) = weights x.center+weights y.center := steps 1 (by change 1 < 5; decide)
  have s2 : weights (base+2) = weights x.right+weights y.right := steps 2 (by change 2 < 5; decide)
  have s3 : weights (base+3) = max (weights base) (weights (base+1)) := steps 3 (by change 3 < 5; decide)
  have s4 : weights (base+4) = max (weights (base+3)) (weights (base+2)) := steps 4 (by change 4 < 5; decide)
  obtain ⟨xl,xc,xr⟩ := hx
  obtain ⟨yl,yc,yr⟩ := hy
  have w0 : weights base ≤ a+b := s0 ▸ add_le_add xl yl
  have w1 : weights (base+1) ≤ a+b := s1 ▸ add_le_add xc yc
  have w2 : weights (base+2) ≤ a+b := s2 ▸ add_le_add xr yr
  have w3 : weights (base+3) ≤ a+b := s3 ▸ max_le w0 w1
  have w4 : weights (base+4) ≤ a+b := s4 ▸ max_le w3 w2
  intro i near
  rcases (show i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 by omega) with rfl | rfl | rfl | rfl | rfl
  · simpa only [Nat.add_zero] using w0
  · exact w1
  · exact w2
  · exact w3
  · exact w4

theorem interpolationWeight (weights : Nat → Nat) (base cap : Nat)
    (horizontal vertical : StencilPins) (samples : StencilMatrix)
    (hx : horizontal.Bounded weights cap) (hy : vertical.Bounded weights cap)
    (known : samples.Bounded weights (2*cap))
    (steps : Weighted weights base (interpolationGates base horizontal vertical samples)) :
    WordWeights weights base 20 (4*cap) := by
  unfold interpolationGates at steps
  obtain ⟨first,rest⟩ := steps.append
  obtain ⟨middle,rest⟩ := rest.append
  obtain ⟨last,rest⟩ := rest.append
  have left := dotStencilWeight weights base cap (2*cap) vertical samples.first hy known.1 first
  have center := dotStencilWeight weights (base+5) cap (2*cap) vertical samples.middle hy known.2.1 middle
  have right := dotStencilWeight weights (base+10) cap (2*cap) vertical samples.last hy known.2.2 last
  have final := dotStencilWeight weights (base+15) cap (cap+2*cap) horizontal ⟨base+4,base+9,base+14⟩ hx
    ⟨left 4 (by decide),center 4 (by decide),right 4 (by decide)⟩ rest
  intro i near
  by_cases first : i < 5
  · exact (left i first).trans (by omega)
  by_cases second : i < 10
  · exact (center.read (wire := base+i) (by omega) (by omega)).trans (by omega)
  by_cases third : i < 15
  · exact (right.read (wire := base+i) (by omega) (by omega)).trans (by omega)
  · exact (final.read (wire := base+i) (by omega) (by omega)).trans (by omega)

end TFNP.MeteredSubdivision
