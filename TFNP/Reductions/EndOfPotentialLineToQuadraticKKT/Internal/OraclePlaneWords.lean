import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.OraclePlaneSemantics
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.PlaneBankEvaluation

/-! # Identify the oracle’s three coefficient words for each face -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open Mesa Backpropagation

def faceAt (field : Nat) : Face :=
  match field with
  | 1 => .side 0 true
  | 2 => .side 0 false
  | 3 => .side 1 true
  | 4 => .side 1 false
  | _ => .center

theorem faceIndex_faceAt (field : Nat) (fits : field < 5) : faceIndex (faceAt field) = field := by
  interval_cases field <;> rfl

theorem faceAt_faceIndex (face : Face) : faceAt (faceIndex face) = face := by
  cases face with
  | center => rfl
  | side axis positive =>
    have h := axis.isLt
    have split : axis = 0 ∨ axis = 1 := by
      rcases (show axis.val = 0 ∨ axis.val = 1 by omega) with h | h
      · exact Or.inl (Fin.ext h)
      · exact Or.inr (Fin.ext h)
    rcases split with rfl | rfl <;> cases positive <;> rfl

def MesaOracle.encodedPlanes (o : MesaOracle) (i : GridAddress o.scale.intervals) : Bits :=
  let s := o.scale
  let nums := s.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
  GridCoordinates.encode o.coefficientWidth (nums.map fun a => (a+(o.centerOffset : Int)).toNat)

theorem encodedPlanes_length (o : MesaOracle) (i : GridAddress o.scale.intervals) :
    (o.encodedPlanes i).length = 15*o.coefficientWidth.length := by
  simp only [MesaOracle.encodedPlanes,GridCoordinates.encode_length,List.length_map,planeNumerators_length]

theorem oraclePlaneWords_correct (o : MesaOracle) (i : GridAddress o.scale.intervals) (field : Nat)
    (fits : field < 5) :
    let nums := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
    let coeff := faceNumerators nums (faceAt field)
    let words := planeWords (o.encodedPlanes i) o.coefficientWidth.length field
    let cap := ((2^o.coefficientWidth.length : Nat) : Rat)
    (coefficientFraction words.1 = 1/2+(coeff.1 : Rat)/cap ∧
      coefficientFraction words.2.1 = 1/2+(coeff.2.1 : Rat)/cap ∧
      coefficientFraction words.2.2 = 1/2+(coeff.2.2 : Rat)/cap) ∧
    (|coefficientFraction words.1-1/2| ≤ 1/8 ∧
      |coefficientFraction words.2.1-1/2| ≤ 1/8 ∧ |coefficientFraction words.2.2-1/2| ≤ 1/8) := by
  let nums := o.scale.planes (o.gridCenter (i 0).val (i 1).val) (i 0).val (i 1).val
  let width := o.coefficientWidth.length
  let cap := ((2^width : Nat) : Rat)
  let enc := o.encodedPlanes i
  let words := planeWords enc width field
  let coeff := faceNumerators nums (faceAt field)
  have lane (column : Nat) (valid : column < 3) :
      3*field+column < nums.length := by rw [show nums.length = 15 from planeNumerators_length ..]; omega
  have digit (column : Nat) (valid : column < 3) :
      let z := nums[3*field+column]'(lane column valid)
      let w := (((enc.drop (3*width*field)).drop (column*width)).take width).reverse
      coefficientFraction w = 1/2+(z : Rat)/cap ∧ |coefficientFraction w-1/2| ≤ 1/8 := by
    let index := 3*field+column
    let z := nums[index]'(lane column valid)
    let w := (((enc.drop (3*width*field)).drop (column*width)).take width).reverse
    have split : 3*width*field+column*width = index*width := by dsimp only [index]; ring
    have wordEq : w = (((enc.drop (index*width)).take width).reverse) := by
      simp only [w,List.drop_drop,split]
    have formula : coefficientFraction w = 1/2+(z : Rat)/cap := by
      rw [wordEq]
      exact oracleWords_at o i index (lane column valid)
    have bounded : |coefficientFraction w-1/2| ≤ 1/8 := by
      have h := oracleWord_signed o i z (List.getElem_mem (lane column valid))
      dsimp only at h
      rwa [oracleWord_fraction o z (mesaPlanes_numerator_bound o i z (List.getElem_mem (lane column valid))),
        ← formula] at h
    exact ⟨formula,bounded⟩
  have a := digit 0 (by decide)
  have x := digit 1 (by decide)
  have y := digit 2 (by decide)
  have cz : coeff.1 = nums[3*field]'(lane 0 (by decide)) := by
    have h : 3*field < nums.length := by simpa only [Nat.add_zero] using lane 0 (by decide)
    simp only [coeff,faceNumerators,faceIndex_faceAt field fits,List.getElem?_eq_getElem h,Option.getD_some]
  have cx : coeff.2.1 = nums[3*field+1]'(lane 1 (by decide)) := by
    simp only [coeff,faceNumerators,faceIndex_faceAt field fits,List.getElem?_eq_getElem (lane 1 (by decide)),Option.getD_some]
  have cy : coeff.2.2 = nums[3*field+2]'(lane 2 (by decide)) := by
    simp only [coeff,faceNumerators,faceIndex_faceAt field fits,List.getElem?_eq_getElem (lane 2 (by decide)),Option.getD_some]
  change (coefficientFraction words.1 = 1/2+(coeff.1 : Rat)/cap ∧
      coefficientFraction words.2.1 = 1/2+(coeff.2.1 : Rat)/cap ∧
      coefficientFraction words.2.2 = 1/2+(coeff.2.2 : Rat)/cap) ∧
    (|coefficientFraction words.1-1/2| ≤ 1/8 ∧
      |coefficientFraction words.2.1-1/2| ≤ 1/8 ∧ |coefficientFraction words.2.2-1/2| ≤ 1/8)
  rw [cz,cx,cy]
  simpa only [words,planeWords,Nat.zero_mul,Nat.one_mul,Nat.add_zero,List.drop_zero] using
    And.intro (And.intro a.1 (And.intro x.1 y.1)) (And.intro a.2 (And.intro x.2 y.2))

end TFNP.QuadraticKKT.StaircaseSmoothing
