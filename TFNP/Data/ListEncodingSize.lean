import TFNP.Data.Circuit.Boolean

/-! # Computing encoded list lengths from encoded element lengths -/

namespace TFNP

open PTime.Encoding

def listEncodingSize {α : Type} (size : α → Nat) : List α → Nat
  | [] => 1
  | a :: rest => 3 + size a + listEncodingSize size rest

theorem listEncodingSize_eq {α : Type} (size : α → Nat) (encode : α → Bits) (encodeListValue : List α → Bits)
    (agrees : ∀ a, size a = (encode a).length)
    (empty : encodeListValue [] = constructor 0 [])
    (extend : ∀ a as, encodeListValue (a :: as) = constructor 1 (encode a ++ (encodeListValue as ++ [])))
    (xs : List α) : listEncodingSize size xs = (encodeListValue xs).length := by
  induction xs with
  | nil => simp [listEncodingSize, empty, constructor, encodeNat_zero]
  | cons a rest ih =>
    rw [listEncodingSize, agrees, ih, extend]
    simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
    omega

theorem listEncodingSize_pos {α : Type} (size : α → Nat) (xs : List α) : 1 ≤ listEncodingSize size xs := by
  cases xs <;> simp [listEncodingSize]
  omega

theorem listEncodingSize_bound {α : Type} (size : α → Nat) (xs : List α) (limit : Nat)
    (fits : ∀ x ∈ xs, size x ≤ limit) : listEncodingSize size xs ≤ 1 + xs.length * (3 + limit) := by
  induction xs with
  | nil => simp [listEncodingSize]
  | cons x xs ih =>
    have head := fits x List.mem_cons_self
    have tail := ih (fun a ha => fits a (List.mem_cons_of_mem x ha))
    simp only [listEncodingSize, List.length_cons, Nat.add_mul, Nat.one_mul]
    omega

end TFNP
