import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OraclePlaneEncoding
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.CoefficientEvaluation

/-! # Read the oracle outputs as normalized signed coefficients -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Backpropagation Mesa EndOfPotentialLine MeteredSubdivision LinearFixpoint

private theorem encode_word (width : List Unit) (values : List Nat) (index : Nat) (valid : index < values.length) :
    ((GridCoordinates.encode width values).drop (index*width.length)).take width.length =
      (Kuhn.writeSlot (width,values[index])).reverse := by
  induction values generalizing index with
  | nil => simp at valid
  | cons first rest ih =>
    let word := (Kuhn.writeSlot (width,first)).reverse
    have length : word.length = width.length := by simp [word,Kuhn.writeSlot_eq]
    change ((word ++ GridCoordinates.encode width rest).drop (index*width.length)).take width.length = _
    cases index with
    | zero => simpa only [Nat.zero_mul,List.drop_zero,List.getElem_cons_zero] using
        (List.take_left' length : (word ++ GridCoordinates.encode width rest).take width.length = word)
    | succ j =>
      have fit : j < rest.length := by simpa using valid
      rw [Nat.succ_mul,Nat.add_comm (j*width.length),← List.drop_drop,List.drop_left' length]
      exact ih j fit

theorem oracleWord_fraction (o : MesaOracle) (z : Int)
    (fits : |z| < (o.centerOffset : Int)) :
    let word := Kuhn.writeSlot (o.coefficientWidth,(z+(o.centerOffset : Int)).toNat)
    coefficientFraction word =
      1/2+(z : Rat)/((2^o.coefficientWidth.length : Nat) : Rat) := by
  let word := Kuhn.writeSlot (o.coefficientWidth,(z+(o.centerOffset : Int)).toNat)
  change coefficientFraction word = _
  have ⟨lo,hi⟩ := abs_lt.mp fits
  have room : (z+(o.centerOffset : Int)).toNat < 2^o.coefficientWidth.length := by
    rw [mesaOracle_capacity]
    omega
  have len : word.length = o.coefficientWidth.length := by simp [word,Kuhn.writeSlot_eq]
  have value : LocalOpt.unsigned word.reverse = (z+(o.centerOffset : Int)).toNat := by
    rw [GridCoordinates.unsigned_reverse]
    dsimp only [word]
    rw [Kuhn.writeSlot_eq,Kuhn.decodeSlot_encodeSlot _ _ room]
  rw [coefficientFraction,digitFraction_unsigned,value,len,add_zero]
  have cast : ((z+(o.centerOffset : Int)).toNat : Rat) = (z : Rat)+(o.centerOffset : Rat) := by
    rw [← Int.cast_natCast,Int.toNat_of_nonneg (by omega : 0 ≤ z+(o.centerOffset : Int)),Int.cast_add,Int.cast_natCast]
  rw [cast,show (2 : Rat)^o.coefficientWidth.length = ((2^o.coefficientWidth.length : Nat) : Rat) by push_cast; rfl,
    mesaOracle_capacity]
  have cPos : (0 : Rat) < o.centerOffset := by rw [mesaOracle_offset]; positivity [mesaScale_precision_pos o]
  push_cast
  field_simp
  ring

theorem oracleWord_signed (o : MesaOracle) (i : GridAddress o.scale.intervals) (z : Int)
    (member : z ∈ o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val) :
    let word := Kuhn.writeSlot (o.coefficientWidth,(z+(o.centerOffset : Int)).toNat)
    |coefficientFraction word-1/2| ≤ 1/8 := by
  dsimp only
  rw [oracleWord_fraction o z (mesaPlanes_numerator_bound o i z member),add_sub_cancel_left]
  have pos : (0 : Rat) < ((2^o.coefficientWidth.length : Nat) : Rat) := by positivity
  rw [abs_div,abs_of_pos pos]
  apply (div_le_iff₀ pos).mpr
  have b : |(z : Rat)| ≤ (7+12*(o.scale.intervals : Rat))*(o.scale.precision : Rat) := by
    exact_mod_cast mesaPlanes_numerator_abs_le o i z member
  have scale : 8*(7+12*(o.scale.intervals : Rat)) ≤ 256*((2^o.addressWidth.length : Nat) : Rat) := by
    have n : (o.scale.intervals : Rat) ≤ 2*((2^o.addressWidth.length : Nat) : Rat) := by
      have h := (mesaScale_intervals o).trans_le (Nat.sub_le ..)
      exact_mod_cast h
    have c : (1 : Rat) ≤ ((2^o.addressWidth.length : Nat) : Rat) := by exact_mod_cast Nat.two_pow_pos o.addressWidth.length
    linarith only [n,c]
  have bound := mul_le_mul_of_nonneg_right scale (Nat.cast_nonneg (α := Rat) o.scale.precision)
  rw [mesaOracle_capacity,mesaOracle_offset]
  push_cast
  push_cast at bound
  linarith only [b,bound]

theorem oracleWords_at (o : MesaOracle) (i : GridAddress o.scale.intervals) (index : Nat) :
    let planes := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    ∀ fits : index < planes.length,
    let z := planes[index]
    let bits := GridCoordinates.encode o.coefficientWidth (planes.map fun a => (a+(o.centerOffset : Int)).toNat)
    coefficientFraction (((bits.drop (index*o.coefficientWidth.length)).take o.coefficientWidth.length).reverse) =
      1/2+(z : Rat)/((2^o.coefficientWidth.length : Nat) : Rat) := by
  let planes := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
  let enc := planes.map fun a => (a+(o.centerOffset : Int)).toNat
  change ∀ fits : index < planes.length,
    coefficientFraction (((GridCoordinates.encode o.coefficientWidth enc).drop
      (index*o.coefficientWidth.length)).take o.coefficientWidth.length).reverse =
      1/2+(planes[index] : Rat)/((2^o.coefficientWidth.length : Nat) : Rat)
  intro fits
  have valid : index < enc.length := by simpa only [enc,List.length_map] using fits
  rw [encode_word _ enc index valid,List.reverse_reverse]
  have z : enc[index] = (planes[index]+(o.centerOffset : Int)).toNat := List.getElem_map ..
  rw [z]
  exact oracleWord_fraction o _ (mesaPlanes_numerator_bound o i _ (List.getElem_mem fits))

end TFNP.QuadraticKKT.StaircaseSmoothing
