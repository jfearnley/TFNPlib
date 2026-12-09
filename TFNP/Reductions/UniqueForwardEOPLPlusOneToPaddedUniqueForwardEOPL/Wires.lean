import TFNP.Data.GridCoordinates
import TFNP.Reductions.UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.Line

/-! # Fixed-width representation of original and padding vertices -/

namespace TFNP.ForwardLinePadding

open PTime.Encoding
open LocalOpt (unsigned)
open UniqueForwardEOPL (Instance)

def potentialAxes (x : Instance) : List Unit := () :: x.potential.outputs.map fun _ => ()

def vertexAxes (x : Instance) : List Unit := () :: (x.successor.inputs ++ potentialAxes x)

def encodeVertex (x : Instance) : Vertex → Bits
  | .original u => false :: (u ++ Kuhn.writeSlot (potentialAxes x, 0))
  | .tail u p => true :: (u ++ Kuhn.writeSlot (potentialAxes x, p))

def decodeVertex (x : Instance) (bits : Bits) : Vertex :=
  let data := bits.tail
  let u := data.take x.successor.inputWidth
  if bits.headD false then
    .tail u (Kuhn.readSlot (data.drop x.successor.inputWidth))
  else .original u

def wireActive (x : Instance) (bits : Bits) : Bool :=
  let v := decodeVertex x bits
  bits.length == (vertexAxes x).length && encodeVertex x v == bits && active x v

def wireNext (x : Instance) (bits : Bits) : Bits :=
  if wireActive x bits then encodeVertex x (successor x (decodeVertex x bits)) else bits

def wireValue (x : Instance) (bits : Bits) : Bits :=
  (Kuhn.writeSlot (potentialAxes x, (decodeVertex x bits).value x)).reverse

private theorem active_owner_width {x : Instance} {v : Vertex} (live : active x v = true) :
    v.owner.length = x.successor.inputWidth := by
  cases v with
  | original v => exact ((active_original_iff x v).mp live).1.2
  | tail v p =>
    have endOfLine := ((active_tail_iff x v p).mp live).1.1
    simp only [UniqueForwardEOPL.IsSolution, UniqueForwardEOPL.checkWith, Bool.and_eq_true, beq_iff_eq] at endOfLine
    exact endOfLine.1.1.2

@[simp] theorem potentialAxes_length (x : Instance) : (potentialAxes x).length = x.potential.outputWidth + 1 := by
  simp [potentialAxes, BooleanCircuit.outputWidth]

theorem encodeVertex_length {x : Instance} {v : Vertex} (live : active x v = true) :
    (encodeVertex x v).length = (vertexAxes x).length := by
  have width := active_owner_width live
  cases v <;> simp [Vertex.owner] at width <;>
    simp [encodeVertex, vertexAxes, Kuhn.writeSlot_eq, width, BooleanCircuit.inputWidth]

theorem decodeVertex_encode {x : Instance} {v : Vertex} (live : active x v = true) :
    decodeVertex x (encodeVertex x v) = v := by
  have width := active_owner_width live
  cases v with
  | original u =>
    change u.length = x.successor.inputWidth at width
    simp [encodeVertex, decodeVertex, ← width]
  | tail u p =>
    change u.length = x.successor.inputWidth at width
    have bound := active_value_le_last live
    change p ≤ lastValue x at bound
    rw [lastValue_eq, ← potentialAxes_length] at bound
    have fits : p < 2 ^ (potentialAxes x).length := by have := Nat.two_pow_pos (potentialAxes x).length; omega
    simp only [decodeVertex, encodeVertex, List.tail_cons, ← width, List.take_left, List.drop_left,
      List.headD_cons, ↓reduceIte, Kuhn.readSlot_eq, Kuhn.writeSlot_eq, Kuhn.decodeSlot_encodeSlot _ _ fits]

theorem wireActive_encode {x : Instance} {v : Vertex} (live : active x v = true) :
    wireActive x (encodeVertex x v) = true := by
  simp [wireActive, encodeVertex_length live, decodeVertex_encode live, live]

theorem wireNext_encode {x : Instance} {v : Vertex} (live : active x v = true) :
    wireNext x (encodeVertex x v) = encodeVertex x (successor x v) := by
  simp [wireNext, wireActive_encode live, decodeVertex_encode live]

theorem wireValue_value {x : Instance} {bits : Bits} (live : wireActive x bits = true) :
    unsigned (wireValue x bits) = (decodeVertex x bits).value x := by
  have activeV := (Bool.and_eq_true_iff.mp live).2
  have fits := active_value_le_last activeV
  rw [lastValue_eq, ← potentialAxes_length] at fits
  rw [wireValue, GridCoordinates.unsigned_reverse, Kuhn.writeSlot_eq, Kuhn.decodeSlot_encodeSlot]
  have positive := Nat.two_pow_pos (potentialAxes x).length
  omega

theorem wireNext_follows {x : Instance} {bits : Bits} (live : wireActive x bits = true)
    (below : unsigned (wireValue x bits) < lastValue x) :
    wireActive x (wireNext x bits) = true ∧ unsigned (wireValue x (wireNext x bits)) = unsigned (wireValue x bits) + 1 := by
  let v := decodeVertex x bits
  have activeV : active x v = true := (Bool.and_eq_true_iff.mp live).2
  have bound : v.value x < lastValue x := (wireValue_value live) ▸ below
  obtain ⟨nextLive, nextValue⟩ := follows activeV bound
  simp only [wireNext, live, ↓reduceIte]
  constructor
  · exact wireActive_encode nextLive
  · rw [wireValue_value (wireActive_encode nextLive), decodeVertex_encode nextLive, nextValue, wireValue_value live]

theorem wireNext_length (x : Instance) (bits : Bits) (width : bits.length = (vertexAxes x).length) :
    (wireNext x bits).length = (vertexAxes x).length := by
  by_cases live : wireActive x bits = true
  · have activeV := (Bool.and_eq_true_iff.mp live).2
    by_cases below : (decodeVertex x bits).value x < lastValue x
    · rw [wireNext, ite_eq_left live]
      exact encodeVertex_length (follows activeV below).1
    · simp only [wireNext, live, ↓reduceIte, successor, activeV, Bool.true_and, below, decide_false]
      exact encodeVertex_length activeV
  · simpa [wireNext, live] using width

@[simp] theorem wireValue_length (x : Instance) (bits : Bits) : (wireValue x bits).length = (potentialAxes x).length := by
  simp [wireValue, Kuhn.writeSlot_eq]

theorem encodeVertex_start (x : Instance) : encodeVertex x (.original x.successor.zero) =
    (vertexAxes x).map fun _ => false := by
  simp [encodeVertex, vertexAxes, BooleanCircuit.zero, Kuhn.writeSlot_eq, List.map_const', List.replicate_add]

theorem wireActive_start {x : Instance} (valid : x.valid = true) :
    wireActive x ((vertexAxes x).map fun _ => false) = true :=
  encodeVertex_start x ▸ wireActive_encode (active_start valid)

theorem wireValue_start {x : Instance} (valid : x.valid = true) :
    unsigned (wireValue x ((vertexAxes x).map fun _ => false)) = 0 := by
  have live := active_start valid
  have value : x.value x.successor.zero = 0 := by
    simp only [Instance.valid, Bool.and_eq_true, beq_iff_eq] at valid
    exact valid.2
  rw [← encodeVertex_start, wireValue_value (wireActive_encode live), decodeVertex_encode live]
  exact value

end TFNP.ForwardLinePadding
