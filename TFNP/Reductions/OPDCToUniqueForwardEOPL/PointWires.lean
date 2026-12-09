import TFNP.Data.GridCoordinates
import TFNP.Problems.OPDC

/-! # Coordinate lists and their fixed-width OPDC point representation -/

namespace TFNP.OPDC

open PTime.Encoding

abbrev GridPoint := List Nat

def InGrid (x : Instance) (p : GridPoint) : Prop := List.Forall₂ (· ≤ ·) p x.bounds

def encodePoint (x : Instance) (p : GridPoint) : Bits := GridCoordinates.encode (GridCoordinates.slotTicks x.bounds) p

theorem pointWidth {x : Instance} (valid : x.valid = true) :
    x.directions.inputWidth = x.bounds.length * x.slotWidth := by
  simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
  exact valid.1.2

@[simp] theorem coordinates_length (x : Instance) (bits : Bits) :
    (coordinates x bits).length = x.bounds.length := by
  simp [coordinates]

theorem pointCheck_iff (x : Instance) (bits : Bits) : pointCheck x bits = true ↔
    bits.length = x.directions.inputWidth ∧ InGrid x (coordinates x bits) := by
  simp only [pointCheck, InGrid, List.forall₂_iff_zip, List.all_eq_true, Bool.and_eq_true, beq_iff_eq,
    decide_eq_true_eq, coordinates_length, true_and]
  constructor
  · rintro ⟨length, all⟩
    exact ⟨length, fun {_ _} h => all _ h⟩
  · rintro ⟨length, all⟩
    exact ⟨length, fun _ h => all h⟩

theorem encodePoint_length (x : Instance) (p : GridPoint) : (encodePoint x p).length = p.length * x.slotWidth := by
  rw [encodePoint, GridCoordinates.encode_length, GridCoordinates.slotTicks_length]
  rfl

theorem coordinates_encodePoint {x : Instance} {p : GridPoint} (fits : InGrid x p) :
    coordinates x (encodePoint x p) = p := by
  have lengths : (GridCoordinates.slotTicks x.bounds).length = x.slotWidth := by
    rw [GridCoordinates.slotTicks_length]
    rfl
  have points : ∀ k ∈ p, k < 2 ^ (GridCoordinates.slotTicks x.bounds).length := by
    intro k member
    obtain ⟨i, hi, same⟩ := List.mem_iff_getElem.mp member
    have j : i < x.bounds.length := fits.length_eq ▸ hi
    have bound := fits.get hi j
    change p[i] ≤ x.bounds[i] at bound
    exact (same ▸ bound).trans_lt (GridCoordinates.bound_fits (List.getElem_mem j))
  change GridCoordinates.decode x.slotWidth x.bounds.length (encodePoint x p) = p
  rw [← lengths, ← fits.length_eq]
  exact GridCoordinates.decode_encode _ _ points

theorem encodePoint_coordinates {x : Instance} {bits : Bits} (valid : x.valid = true)
    (fits : bits.length = x.directions.inputWidth) : encodePoint x (coordinates x bits) = bits := by
  have lengths : (GridCoordinates.slotTicks x.bounds).length = x.slotWidth := by
    rw [GridCoordinates.slotTicks_length]
    rfl
  change GridCoordinates.encode (GridCoordinates.slotTicks x.bounds) (GridCoordinates.decode x.slotWidth x.bounds.length bits) = bits
  rw [← lengths]
  exact GridCoordinates.encode_decode _ _ _ (by rw [fits, pointWidth valid, lengths])

theorem check_encodePoint {x : Instance} {p : GridPoint} (valid : x.valid = true) (fits : InGrid x p) :
    pointCheck x (encodePoint x p) = true := by
  apply (pointCheck_iff _ _).mpr
  rw [coordinates_encodePoint fits, encodePoint_length, pointWidth valid, fits.length_eq]
  exact ⟨rfl, fits⟩

theorem encodePoint_injective {x : Instance} {p q : GridPoint} (hp : InGrid x p) (hq : InGrid x q)
    (same : encodePoint x p = encodePoint x q) : p = q := by
  simpa only [coordinates_encodePoint hp, coordinates_encodePoint hq] using congrArg (coordinates x) same

end TFNP.OPDC
