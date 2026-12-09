import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierWires

/-! # OPDC's successor and potential on circuit wires -/

namespace TFNP.OPDC.SliceWalk

open PTime.Encoding
open LocalOpt (unsigned)

def potentialAxes (x : Instance) : List Unit := () :: () :: x.bounds.flatMap fun _ => roundTicks x

def wireNext (x : Instance) (bits : Bits) : Bits :=
  if wireVertex x bits then encodeVertex x (successor x (decodeVertex x bits)) else bits

def wirePotential (x : Instance) (bits : Bits) : Bits :=
  (Kuhn.writeSlot (potentialAxes x, potential x (decodeVertex x bits))).reverse

private theorem potentialAxes_length (x : Instance) : (potentialAxes x).length = 2 + x.bounds.length * rounds x := by
  simp [potentialAxes, List.length_flatMap, List.map_const', List.sum_replicate]
  omega

private theorem potential_fits {x : Instance} {v : Vertex} (fits : v.Fits x) :
    potential x v < 2 ^ (potentialAxes x).length := by
  cases v with
  | source | sink => exact Nat.two_pow_pos _
  | atFrontier f =>
    obtain ⟨len, logs⟩ := fits
    have baseBound : rounds x ≤ 2 ^ rounds x := by
      generalize rounds x = n
      induction n with
      | zero => simp
      | succ n ih =>
        have pos := Nat.two_pow_pos n
        rw [Nat.pow_succ]
        omega
    have fitsDigits : ∀ d ∈ (f.map List.length).reverse, d < rounds x := by
      intro d member
      obtain ⟨log, found, eq⟩ := List.mem_map.mp (List.mem_reverse.mp member)
      exact eq ▸ (logs log found).1
    have lt := Nat.ofDigits_lt_base_pow_length (rounds_gt_one x) fitsDigits
    simp only [List.length_reverse, List.length_map, len] at lt
    have grows := Nat.pow_le_pow_left baseBound x.bounds.length
    rw [← Nat.pow_mul, Nat.mul_comm (rounds x)] at grows
    rw [potential, potentialAxes_length, Nat.pow_add]
    change frontierClock x f + 1 < 2 ^ 2 * 2 ^ (x.bounds.length * rounds x)
    have pos := Nat.two_pow_pos (x.bounds.length * rounds x)
    change frontierClock x f < rounds x ^ x.bounds.length at lt
    omega

@[simp] theorem wirePotential_length (x : Instance) (bits : Bits) :
    (wirePotential x bits).length = (potentialAxes x).length := by
  simp [wirePotential, Kuhn.writeSlot_eq]

theorem wirePotential_value {x : Instance} {bits : Bits} (fits : (decodeVertex x bits).Fits x) :
    unsigned (wirePotential x bits) = potential x (decodeVertex x bits) := by
  rw [wirePotential, GridCoordinates.unsigned_reverse, Kuhn.writeSlot_eq, Kuhn.decodeSlot_encodeSlot]
  exact potential_fits fits

theorem wireNext_from_vertex {x : Instance} {v : Vertex} (valid : x.valid = true) (fits : v.Fits x) :
    wireNext x (encodeVertex x v) = encodeVertex x (successor x v) := by
  simp [wireNext, wireVertex_encode valid fits, decodeVertex_encode valid fits]

theorem wireNext_of_active {x : Instance} {bits : Bits} (active : wireNext x bits ≠ bits) :
    wireVertex x bits = true ∧ successor x (decodeVertex x bits) ≠ decodeVertex x bits := by
  by_cases good : wireVertex x bits = true
  · have canonical : encodeVertex x (decodeVertex x bits) = bits := by
      simpa [wireVertex] using (Bool.and_eq_true_iff.mp good).2
    refine ⟨good, fun same => active ?_⟩
    simp [wireNext, good, same, canonical]
  · simp [wireNext, good] at active

theorem wireNext_length {x : Instance} {bits : Bits} (valid : x.valid = true)
    (width : bits.length = (vertexAxes x).length) : (wireNext x bits).length = (vertexAxes x).length := by
  by_cases active : wireNext x bits = bits
  · rwa [active]
  · obtain ⟨canonical, move⟩ := wireNext_of_active active
    have fits := fits_successor valid (fits_of_active move)
    simpa only [wireNext, canonical, ↓reduceIte] using encodeVertex_length valid fits

theorem wire_recover_end {x : Instance} {bits : Bits} (valid : x.valid = true)
    (active : wireNext x bits ≠ bits)
    (finish : wireNext x (wireNext x bits) = wireNext x bits ∨
      unsigned (wirePotential x (wireNext x bits)) ≤ unsigned (wirePotential x bits)) :
    IsSolution x (recoverEnd x (decodeVertex x bits)) := by
  obtain ⟨canonical, moves⟩ := wireNext_of_active active
  have fits := fits_of_active moves
  have nextFits := fits_successor valid fits
  have before : wireNext x bits = encodeVertex x (successor x (decodeVertex x bits)) := by simp [wireNext, canonical]
  have fitsDecoded : (decodeVertex x (wireNext x bits)).Fits x := by
    rwa [before, decodeVertex_encode valid nextFits]
  apply recoverEnd_correct valid moves
  rcases finish with stops | falls
  · rw [before, wireNext_from_vertex valid nextFits] at stops
    have same := congrArg (decodeVertex x) stops
    rw [decodeVertex_encode valid (fits_successor valid nextFits), decodeVertex_encode valid nextFits] at same
    exact Or.inl same
  · rw [wirePotential_value fitsDecoded, wirePotential_value fits, before, decodeVertex_encode valid nextFits] at falls
    exact Or.inr falls

theorem wire_recover_overlap {x : Instance} {bits other : Bits} (valid : x.valid = true)
    (active : wireNext x bits ≠ bits) (otherActive : wireNext x other ≠ other) (distinct : bits ≠ other)
    (overlap : unsigned (wirePotential x bits) = unsigned (wirePotential x other) ∨
      (unsigned (wirePotential x bits) < unsigned (wirePotential x other) ∧
        unsigned (wirePotential x other) < unsigned (wirePotential x (wireNext x bits)))) :
    IsSolution x (recoverOverlap x (decodeVertex x bits) (decodeVertex x other)) := by
  obtain ⟨wireL, movesL⟩ := wireNext_of_active active
  obtain ⟨wireR, movesR⟩ := wireNext_of_active otherActive
  have fitsL := fits_of_active movesL
  have fitsR := fits_of_active movesR
  have nextFits := fits_successor valid fitsL
  have next : wireNext x bits = encodeVertex x (successor x (decodeVertex x bits)) := by simp [wireNext, wireL]
  have fitsDecoded : (decodeVertex x (wireNext x bits)).Fits x := by
    rwa [next, decodeVertex_encode valid nextFits]
  rw [wirePotential_value fitsL, wirePotential_value fitsR, wirePotential_value fitsDecoded,
    next, decodeVertex_encode valid nextFits] at overlap
  have canonicalL : encodeVertex x (decodeVertex x bits) = bits := by
    simpa [wireVertex] using (Bool.and_eq_true_iff.mp wireL).2
  have canonicalR : encodeVertex x (decodeVertex x other) = other := by
    simpa [wireVertex] using (Bool.and_eq_true_iff.mp wireR).2
  apply recoverOverlap_correct valid movesL movesR _ overlap
  intro same
  exact distinct (canonicalL.symm.trans ((congrArg (encodeVertex x) same).trans canonicalR))

end TFNP.OPDC.SliceWalk
