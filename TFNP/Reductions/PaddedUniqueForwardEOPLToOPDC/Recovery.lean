import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.Duplicate
import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.Opposing
import Mathlib.Data.List.TakeDrop

/-! # Returning a padded forward-line answer from an OPDC witness -/

namespace TFNP.PaddedLineBisection

open PTime.Encoding
open PaddedUniqueForwardEOPL (Instance Answer)

def attachCube (input : Instance × BooleanCircuit) : OPDC.Instance := ⟨cubeBounds input.1, input.2⟩

def recoverPair (x : Instance) (left right : Bits) (axis : Option Nat) : Answer :=
  let lp := guesses x left
  let rp := guesses x right
  let interval := whole x
  match (walk x interval lp).broken, (walk x interval rp).broken with
  | some answer, _ | _, some answer => answer
  | none, none =>
    match axis with
    | none => duplicateBlocks x interval lp rp
    | some i => opposingBlocks x interval i lp rp

def recover (input : Instance × OPDC.Answer) : Answer :=
  let (x, result) := input
  if x.valid then
    match result with
    | .fixedPoint p =>
      let run := walk x (whole x) (guesses x p)
      run.broken.getD (.lastOrBadStep run.decoded)
    | .duplicate _ p q => recoverPair x p q none
    | .opposing slice p q => recoverPair x p q (some (slice.length - 1))
    | .invalidInstance | .outward .. => .invalidInstance
  else .invalidInstance

theorem coordinateSlots (x : Instance) (c : BooleanCircuit) : (attachCube (x, c)).slotWidth = 1 := by
  have unit : (LinearSystem.magnitudeWidth 1).length = 1 := by
    rw [LinearSystem.magnitudeWidth, ite_eq_right (by decide)]
    change (() :: LinearSystem.magnitudeWidth 0).length = 1
    simp [LinearSystem.magnitudeWidth]
  have fold (ticks : List Unit) :
      ((ticks.map fun _ => (1 : Nat)).foldl (fun w k => max w (LinearSystem.magnitudeWidth k).length) 1) = 1 := by
    induction ticks with
    | nil => rfl
    | cons _ ticks ih => simpa only [List.map_cons, List.foldl_cons, unit, max_self] using ih
  exact fold (inputAxes x)

def bitCoordinate (b : Bool) : Nat := if b then 1 else 0

theorem cubeCoordinates (x : Instance) (c : BooleanCircuit) {bits : Bits}
    (width : bits.length = (inputAxes x).length) :
    OPDC.coordinates (attachCube (x, c)) bits = bits.map bitCoordinate := by
  unfold OPDC.coordinates
  rw [coordinateSlots]
  have dims : (attachCube (x, c)).bounds.length = bits.length := by simp [attachCube, cubeBounds, width]
  rw [dims]
  apply List.ext_getElem
  · simp
  · intro i left right
    have inside : i < bits.length := by simpa only [List.length_map] using right
    simp only [List.getElem_map, List.getElem_range, Nat.mul_one]
    rw [List.take_one_drop_eq_of_lt_length inside]
    change LocalOpt.unsigned [bits[i]] = bitCoordinate bits[i]
    cases bits[i] <;> rfl

end TFNP.PaddedLineBisection
