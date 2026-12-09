import TFNP.Data.BinaryMagnitude
import TFNP.Reductions.LinearFixpointToEndOfLine.DyadicWidth
import TFNP.Reductions.LinearFixpointToEndOfLine.BirdDeterminant
import PTime.Compile

/-!
# Computing the determinant modulus width

The total binary widths of the integer entries bound each individual
entry. Fold the matrix shape into a unary exponent for the dyadic modulus
constructor.
-/

namespace TFNP.LinearSystem
open PTime PTime.Encoding PTime.TM

def determinantWidth (input : List Unit × MatrixTable Int × List Int) : List Unit :=
  let (axes, matrix, extra) := input
  let n := () :: axes
  let width := matrix.flatMap (fun row => row.flatMap fun a => magnitudeWidth a.natAbs) ++
    extra.flatMap fun a => magnitudeWidth a.natAbs
  () :: () :: n.flatMap (fun _ => n ++ width)

private theorem flatMap_uniform_length {α β : Type} (xs : List α) (ys : List β) :
    (xs.flatMap fun _ => ys).length = xs.length * ys.length := by
  simp [List.length_flatMap]

theorem determinantWidth_length (axes : List Unit) (matrix : MatrixTable Int) (extra : List Int) :
    (determinantWidth (axes, matrix, extra)).length =
      (axes.length + 1 + ((matrix.flatMap (fun row => row.flatMap fun a => magnitudeWidth a.natAbs)) ++
        (extra.flatMap fun a => magnitudeWidth a.natAbs)).length) * (axes.length + 1) + 2 := by
  simp only [determinantWidth, List.length_cons, flatMap_uniform_length, List.length_append]
  rw [Nat.mul_comm (axes.length+1)]

private theorem width_le_flatMap {α : Type} (xs : List α) (f : α → List Unit) (a : α) (ha : a ∈ xs) :
    (f a).length ≤ (xs.flatMap f).length := by
  rw [List.length_flatMap]
  exact List.le_sum_of_mem (List.mem_map.mpr ⟨a, ha, rfl⟩)

def determinantCoefficientWidth (matrix : MatrixTable Int) (extra : List Int) : Nat :=
  ((matrix.flatMap (fun row => row.flatMap fun a => magnitudeWidth a.natAbs)) ++
    (extra.flatMap fun a => magnitudeWidth a.natAbs)).length

theorem matrixEntry_width (matrix : MatrixTable Int) (extra : List Int) (row : List Int) (value : Int)
    (present : row ∈ matrix) (inRow : value ∈ row) :
    value.natAbs < 2^(determinantCoefficientWidth matrix extra) := by
  apply (magnitudeWidth_spec _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  exact (width_le_flatMap row (fun a => magnitudeWidth a.natAbs) value inRow).trans
    ((width_le_flatMap matrix (fun r => r.flatMap fun a => magnitudeWidth a.natAbs) row present).trans
      (by simp [determinantCoefficientWidth]))

theorem extraEntry_width (matrix : MatrixTable Int) (extra : List Int) (value : Int) (present : value ∈ extra) :
    value.natAbs < 2^(determinantCoefficientWidth matrix extra) := by
  apply (magnitudeWidth_spec _).trans_le
  apply Nat.pow_le_pow_right (by decide)
  exact (width_le_flatMap extra (fun a => magnitudeWidth a.natAbs) value present).trans
    (by simp [determinantCoefficientWidth])

def determinantModulus (input : List Unit × MatrixTable Int × List Int) : Nat :=
  dyadicModulus (determinantWidth input)

theorem determinantModulus_succ (axes : List Unit) (matrix : MatrixTable Int) (extra : List Int) :
    determinantModulus (axes, matrix, extra) + 1 =
      2^((axes.length + 1 + determinantCoefficientWidth matrix extra) * (axes.length + 1) + 2) := by
  unfold determinantModulus dyadicModulus
  rw [determinantWidth_length]
  exact Nat.sub_add_cancel (Nat.one_le_pow _ _ (by decide))

ptime_encoding determinantWidthEncoding : List Unit
private theorem nat_zero : encodeNat 0 = [false] := by simp [encodeNat, digits, frame]
private theorem nat_one : encodeNat 1 = [true, true, false] := by simp [encodeNat, digits, frame]

private theorem determinantWidthEncoding_agrees (xs : List Unit) :
    determinantWidthEncoding.encode xs = dyadicWidthEncoding.encode xs := by
  induction xs with
  | nil =>
    change encodeNat 0 ++ [] = [false]
    rw [List.append_nil, nat_zero]
  | cons x xs ih =>
    cases x
    change encodeNat 1 ++ (encodeUnit () ++ (determinantWidthEncoding.encode xs ++ [])) =
      true :: true :: false :: false :: dyadicWidthEncoding.encode xs
    rw [nat_one, List.append_nil, ih]
    rfl

ptime_compile determinantWidth
private noncomputable def compiledDyadicModulus :
    @TM.Certificate (List Unit) (fun _ => Nat) determinantWidthEncoding
      (fun _ => natBinaryEncoding) dyadicModulus :=
  retypeCertificate dyadicModulusCertificate id dyadicModulus determinantWidthEncoding_agrees (fun _ => rfl)

noncomputable def determinantModulusCertificate :=
  compiledDyadicModulus.comp determinantWidth_tm_certificate


end TFNP.LinearSystem
