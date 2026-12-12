import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OracleWordSemantics
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PlaneEvaluation

/-! # The exact affine pieces represented by the oracle numerators -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation

def faceIndex : Face → Nat
  | .center => 0
  | .side axis positive => 1+2*axis.val+(if positive then 0 else 1)

theorem faceIndex_lt (face : Face) : faceIndex face < 5 := by
  cases face with
  | center => decide
  | side axis positive =>
    have fit := axis.isLt
    cases positive <;> simp only [faceIndex,Bool.false_eq_true,↓reduceIte] <;> omega

theorem planeNumerators_length (s : MesaScale) (center : Int × Int × Int) (x y : Nat) :
    (s.planes center x y).length = 15 := by
  rcases center with ⟨a,gx,gy⟩
  rfl

def faceNumerators (planes : List Int) (face : Face) : Int × Int × Int :=
  let index := 3*faceIndex face
  (planes[index]?.getD 0,planes[index+1]?.getD 0,planes[index+2]?.getD 0)

noncomputable def affineNumerators (precision : Nat) (coeff : Int × Int × Int) (p : Point) : Rat :=
  ((coeff.1 : Rat)+(coeff.2.1 : Rat)*p 0+(coeff.2.2 : Rat)*p 1)/(precision : Rat)

theorem mesaScale_planes_piece (s : MesaScale) (center : Int × Int × Int) (x y : Nat) (p : Point)
    (precision : 0 < s.precision) (intervals : 0 < s.intervals) (face : Face) :
    affineNumerators s.precision (faceNumerators (s.planes center x y) face) p =
      (s.centerSample center x y).piece (meshSize s.intervals) (12*(s.intervals : Rat)) p face := by
  have w : (0 : Rat) < s.precision := by exact_mod_cast precision
  have n : (0 : Rat) < s.intervals := by exact_mod_cast intervals
  rcases center with ⟨a,gx,gy⟩
  cases face with
  | center =>
    simp only [affineNumerators,faceNumerators,faceIndex,Nat.mul_zero,Nat.zero_add,MesaScale.planes,
      List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,MesaScale.centerSample,Sample.piece,Sample.plane,
      dot,Fin.sum_univ_two,MesaScale.gridPosition,↓reduceIte,show (1 : Fin 2) ≠ 0 by decide]
    field_simp
    ring
  | side axis positive =>
    have axisCases : axis = 0 ∨ axis = 1 := by
      have bound := axis.isLt
      rcases (show axis.val = 0 ∨ axis.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases axisCases with rfl | rfl <;> cases positive <;>
      simp only [affineNumerators,faceNumerators,faceIndex,MesaScale.planes,MesaScale.centerSample,Sample.piece,
        Sample.plane,dot,Fin.sum_univ_two,MesaScale.gridPosition,oriented,show (1 : Fin 2) ≠ 0 by decide,
        Bool.false_eq_true,↓reduceIte,meshSize,Fin.val_zero,Fin.val_one,Nat.reduceAdd,Nat.reduceMul,
        List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some,Int.cast_add,Int.cast_sub,Int.cast_mul,
        Int.cast_natCast,Int.cast_ofNat,Nat.cast_mul,Nat.cast_ofNat] <;> field_simp <;> ring

theorem oracleGrid_piece (o : MesaOracle) (i : GridAddress o.scale.intervals) (p : Point) (face : Face) :
    let s := o.scale
    let planes := s.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    affineNumerators s.precision (faceNumerators planes face) p =
      (o.gridSample i).piece (meshSize s.intervals) (12*(s.intervals : Rat)) p face :=
  mesaScale_planes_piece o.scale _ _ _ p (mesaScale_precision_pos o) (mesaScale_intervals_pos o) face

theorem planeValue_of_words (u v : Rat) (digits : Bits × Bits × Bits) (cap : Nat) (coeff : Int × Int × Int)
    (a : coefficientFraction digits.1 = 1/2+(coeff.1 : Rat)/(cap : Rat))
    (x : coefficientFraction digits.2.1 = 1/2+(coeff.2.1 : Rat)/(cap : Rat))
    (y : coefficientFraction digits.2.2 = 1/2+(coeff.2.2 : Rat)/(cap : Rat)) :
    planeValue u v digits =
      1/2+((coeff.1 : Rat)+(coeff.2.1 : Rat)*u+(coeff.2.2 : Rat)*v)/(4*cap) := by
  rw [planeValue,a,x,y]
  ring

end TFNP.QuadraticKKT.StaircaseSmoothing
