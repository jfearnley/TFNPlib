import TFNP.Core.Encodings

/-!
# Dyadic bounds for exact linear algebra

The internal unary width is available from structural size bounds. A
streaming certificate serializes the binary modulus by emitting one
one-digit per width element.
-/

namespace TFNP.LinearSystem

open PTime PTime.Encoding PTime.TM PTime.TM.Raw

private def axisBits : List Unit → Bits
  | [] => [false]
  | _ :: rest => true :: true :: false :: false :: axisBits rest

@[instance_reducible]
def dyadicWidthEncoding : BinaryEncoding (List Unit) where
  encode := axisBits
  encode_injective := by
    intro xs
    induction xs with
    | nil =>
      intro ys equal
      cases ys <;> simp_all [axisBits]
    | cons x xs ih =>
      intro ys equal
      cases ys with
      | nil => simp [axisBits] at equal
      | cons y ys =>
        have tail : axisBits xs = axisBits ys := by simpa [axisBits] using equal
        rw [ih tail, Subsingleton.elim x y]

/-- One less than the supplied dyadic capacity. The positive modulus is
obtained by adding one. -/
def dyadicModulus (width : List Unit) : Nat := 2 ^ width.length - 1

private theorem digits_dyadicModulus (width : List Unit) :
    digits (dyadicModulus width) = List.replicate width.length true := by
  induction width with
  | nil =>
    rw [show dyadicModulus [] = 0 from rfl, digits]
    rfl
  | cons tick rest ih =>
    have positive : 1 ≤ 2 ^ rest.length := Nat.one_le_pow _ _ (by decide)
    have repr : dyadicModulus (tick :: rest) = 2 * dyadicModulus rest + 1 := by
      simp only [dyadicModulus, List.length_cons, Nat.pow_succ]
      omega
    have half : (2 * dyadicModulus rest + 1) / 2 = dyadicModulus rest := by omega
    have low : (2 * dyadicModulus rest + 1) % 2 = 1 := by omega
    rw [repr, digits, ite_eq_right (by omega), half, low, ih, List.length_cons, List.replicate_add]
    rfl

private inductive WidthPhase
  | first | tagDigit | tagEnd | unit | done
  deriving DecidableEq

private instance : Fintype WidthPhase where
  elems := {.first, .tagDigit, .tagEnd, .unit, .done}
  complete phase := by cases phase <;> simp

private def modulusStream : Streaming.Transducer WidthPhase where
  initial := .first
  next
    | .first, true => .tagDigit
    | .first, false => .done
    | .tagDigit, _ => .tagEnd
    | .tagEnd, _ => .unit
    | .unit, _ => .first
    | .done, _ => .done
  emit
    | .first, false => [false]
    | .unit, _ => [true, true]
    | _, _ => []
  blockBound := 2
  emit_length phase bit := by cases phase <;> cases bit <;> decide
  finish_length _ := by decide

private theorem scan_width (width : List Unit) :
    (modulusStream.scan .first (axisBits width)).2 =
      frame (List.replicate width.length true) := by
  induction width with
  | nil => rfl
  | cons tick rest ih =>
    cases tick
    change true :: true :: (modulusStream.scan .first (axisBits rest)).2 =
      true :: true :: frame (List.replicate rest.length true)
    rw [ih]

noncomputable def dyadicModulusCertificate :
    @TM.Certificate (List Unit) (fun _ => Nat) dyadicWidthEncoding
      (fun _ => natBinaryEncoding) dyadicModulus :=
  retypeCertificate modulusStream.certificate dyadicWidthEncoding.encode dyadicModulus
    (fun _ => rfl) fun width => by
      change encodeNat (dyadicModulus width) = modulusStream.translate (dyadicWidthEncoding.encode width)
      rw [encodeNat, digits_dyadicModulus]
      change _ = (modulusStream.scan .first (axisBits width)).2 ++ []
      rw [List.append_nil, scan_width]

end TFNP.LinearSystem
