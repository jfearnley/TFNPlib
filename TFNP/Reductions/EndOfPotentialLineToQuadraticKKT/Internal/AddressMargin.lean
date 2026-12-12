import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ExtractAddress
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.SoftAddress

/-!
# An address safely inside a dyadic cell

A point bounded away from both ends of its finest dyadic cell stays
away from every coarser threshold during extraction. The resulting
bits are the library's existing fixed-width grid address.
-/

namespace TFNP.QuadraticKKT.Backpropagation

open BooleanArithmetic MeteredSubdivision

theorem addressBits_of_dyadic_cell (slots : List Unit) (value : Nat) (fraction margin : Rat)
    (fits : value < (2 : Nat)^slots.length) (marginPos : 0 < margin)
    (left : margin*(↑((2 : Nat)^slots.length) : Rat) ≤ fraction)
    (right : margin*(↑((2 : Nat)^slots.length) : Rat) ≤ 1-fraction) :
    let x := ((value : Rat)+fraction)/(↑((2 : Nat)^slots.length) : Rat)
    AddressMargin margin slots x ∧ addressBits slots x = gridAddress slots.length value := by
  induction slots generalizing value with
  | nil => exact ⟨trivial,rfl⟩
  | cons head slots ih =>
    let cut := (2 : Nat)^slots.length
    let width := (cut : Rat)*2
    let x := ((value : Rat)+fraction)/width
    have cutPos : (0 : Rat) < cut := by dsimp only [cut]; positivity
    have widthPos : 0 < width := by dsimp only [width]; positivity
    have den : (↑((2 : Nat)^(head::slots).length) : Rat) = width := by
      simp only [List.length_cons,pow_succ,Nat.cast_mul,Nat.cast_ofNat,width,cut]
    rw [den] at left right
    dsimp only
    rw [den]
    change AddressMargin margin (head::slots) x ∧
      addressBits (head::slots) x = gridAddress (head::slots).length value
    have leftSmall : margin*(cut : Rat) ≤ fraction := by
      dsimp only [width] at left
      nlinarith only [left,mul_pos marginPos cutPos]
    have rightSmall : margin*(cut : Rat) ≤ 1-fraction := by
      dsimp only [width] at right
      nlinarith only [right,mul_pos marginPos cutPos]
    have widthFit : value < cut*2 := by simpa only [List.length_cons,pow_succ] using fits
    by_cases upper : cut ≤ value
    · have castUpper : (cut : Rat) ≤ value := by exact_mod_cast upper
      have distance : margin ≤ x-1/2 := by
        have order : (margin+1/2)*width ≤ (value : Rat)+fraction := by
          dsimp only [width] at left ⊢
          linarith only [left,castUpper]
        have le := (le_div_iff₀ widthPos).mpr order
        exact (le_sub_iff_add_le).mpr le
      have high : (1/2 : Rat) ≤ x := by linarith only [distance,marginPos]
      have bitEq : leadingBit x = true := decide_eq_true high
      have remainder : leadingRemainder x = (((value-cut : Nat) : Rat)+fraction)/(cut : Rat) := by
        unfold leadingRemainder
        rw [bitEq,Nat.cast_sub upper]
        simp only [bit,↓reduceIte,x,width]
        field_simp
        ring
      obtain ⟨rest,word⟩ := ih (value-cut) (by change value-cut < cut; omega) leftSmall rightSmall
      constructor
      · change margin ≤ |x-1/2| ∧ AddressMargin margin slots (leadingRemainder x)
        rw [abs_of_nonneg (sub_nonneg.mpr high),remainder]
        exact ⟨distance,rest⟩
      · rw [addressBits,bitEq,remainder,word]
        simp only [List.length_cons,gridAddress,cut,ite_eq_left upper]
    · have below : (value : Rat)+1 ≤ cut := by exact_mod_cast (Nat.succ_le_of_lt (lt_of_not_ge upper))
      have distance : margin ≤ 1/2-x := by
        have order : (value : Rat)+fraction ≤ (1/2-margin)*width := by
          dsimp only [width] at right ⊢
          linarith only [right,below]
        have le := (div_le_iff₀ widthPos).mpr order
        linarith only [le]
      have low : x < (1/2 : Rat) := by linarith only [distance,marginPos]
      have bitEq : leadingBit x = false := decide_eq_false (not_le_of_gt low)
      have remainder : leadingRemainder x = ((value : Rat)+fraction)/(cut : Rat) := by
        unfold leadingRemainder
        rw [bitEq]
        simp only [bit,Bool.false_eq_true,↓reduceIte,sub_zero,x,width]
        field_simp
      obtain ⟨rest,word⟩ := ih value (lt_of_not_ge upper) leftSmall rightSmall
      constructor
      · change margin ≤ |x-1/2| ∧ AddressMargin margin slots (leadingRemainder x)
        rw [abs_of_nonpos (sub_nonpos.mpr low.le),neg_sub,remainder]
        exact ⟨distance,rest⟩
      · rw [addressBits,bitEq,remainder,word]
        simp only [List.length_cons,gridAddress,cut,ite_eq_right upper]

end TFNP.QuadraticKKT.Backpropagation
