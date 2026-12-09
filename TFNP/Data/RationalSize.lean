import TFNP.Data.Rational
import PTime.Encoding.BinaryCodec

/-! # Computable lengths of the binary rational representation -/

namespace TFNP.Rational

open PTime.Encoding

def bitCount (n : Nat) : Nat :=
  if n = 0 then 0 else bitCount (n / 2) + 1
termination_by n

theorem bitCount_eq (n : Nat) : bitCount n = (digits n).length := by
  rw [bitCount, digits]
  split
  · rfl
  · rename_i h
    simp only [List.length_append, List.length_cons, List.length_nil, bitCount_eq (n / 2)]
termination_by n

def encodedLength (q : Rational) : Nat :=
  4 + 2 * bitCount q.numerator.natAbs + 2 * bitCount q.denominator

theorem encodedLength_eq (q : Rational) :
    q.encodedLength = (Rational.binaryEncoding.encode q).length := by
  rcases q with ⟨n, d⟩
  change 4 + 2 * bitCount n.natAbs + 2 * bitCount d =
    (constructor 0 (encodeInt n ++ (encodeNat d ++ []))).length
  simp only [bitCount_eq, constructor, List.length_append, encodeNat_length, encodeInt_length,
    List.length_nil]
  rw [show (digits 0).length = 0 by simp [digits]]
  omega

ptime_compile encodedLength

end TFNP.Rational
