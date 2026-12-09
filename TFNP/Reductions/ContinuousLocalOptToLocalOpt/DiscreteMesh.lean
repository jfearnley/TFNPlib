import TFNP.Problems.ContinuousLocalOpt.BoundedTotality
import TFNP.Reductions.ContinuousLocalOptToLocalOpt.Arithmetic
import TFNP.Reductions.LinearFixpointToEndOfLine.GridWireProgram
import TFNP.Reductions.LinearFixpointToEndOfLine.DeterminantWidth

/-!
# A binary grid for the local-search reduction

Every string of the chosen width decodes to three grid indices. A decoded
index above the mesh denominator is clamped to the last grid point.
The same width suffices to encode every rounded update and integer cost.
-/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit LinearSystem Kuhn

def discreteMesh (data : InstanceData) : Nat :=
  2 * (1 + 2 * data.lipschitz.numerator.natAbs * data.epsilon.denominator)

theorem discreteMesh_eq (data : InstanceData) (εValid : data.epsilon.valid = true)
    (lipValid : data.lipschitz.valid = true) :
    discreteMesh data = 2 * meshDenominator data.epsilon.toRat data.lipschitz.toRat := by
  rw [discreteMesh,meshDenominator,← (Rational.fields_of_valid _ εValid).2,
    ← (Rational.fields_of_valid _ lipValid).1]

theorem discreteMesh_positive (data : InstanceData) : 0 < discreteMesh data := by
  unfold discreteMesh
  omega

theorem discreteMesh_bound (data : InstanceData) (εValid : data.epsilon.valid = true)
    (lipValid : data.lipschitz.valid = true) (εPositive : 0 < data.epsilon.toRat)
    (lipNonneg : 0 ≤ data.lipschitz.toRat) :
    2 * data.lipschitz.toRat / (discreteMesh data : Rat) ≤ data.epsilon.toRat / 2 := by
  have bound := meshDenominator_bound data.epsilon.toRat data.lipschitz.toRat εPositive lipNonneg
  rw [discreteMesh_eq data εValid lipValid,Nat.cast_mul,Nat.cast_ofNat,show (2 : Rat) * meshDenominator data.epsilon.toRat data.lipschitz.toRat =
    (meshDenominator data.epsilon.toRat data.lipschitz.toRat : Rat) * 2 by ring,div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right bound (by norm_num : (0 : Rat) ≤ 2)

def coordinateTicks (data : InstanceData) : List Unit :=
  [(),(),(),()] ++ magnitudeWidth data.lipschitz.numerator.natAbs ++ magnitudeWidth data.epsilon.denominator

def discreteVertexAxes (data : InstanceData) : List Unit :=
  let width := coordinateTicks data
  width ++ width ++ width

private theorem fitsMagnitude (n : Nat) : n < 2^(magnitudeWidth n).length := by
  rw [magnitudeWidth]
  split
  · rename_i zero
    simp [zero]
  · rw [List.length_cons,pow_succ]
    have half := fitsMagnitude (n/2)
    omega
termination_by n

theorem discreteMesh_fits (data : InstanceData) : discreteMesh data < 2^(coordinateTicks data).length := by
  let a := (magnitudeWidth data.lipschitz.numerator.natAbs).length
  let b := (magnitudeWidth data.epsilon.denominator).length
  have left : data.lipschitz.numerator.natAbs ≤ 2^a := (fitsMagnitude _).le
  have right : data.epsilon.denominator ≤ 2^b := (fitsMagnitude _).le
  have product : data.lipschitz.numerator.natAbs * data.epsilon.denominator ≤ 2^a * 2^b :=
    Nat.mul_le_mul left right
  have positive : 1 ≤ (2 : Nat)^a * 2^b :=
    Nat.mul_pos (Nat.two_pow_pos _) (Nat.two_pow_pos _)
  have width : (coordinateTicks data).length = 4+a+b := by
    simp only [coordinateTicks,List.length_append,List.length_cons,List.length_nil,a,b]
  rw [width]
  rw [pow_add,pow_add,show (2 : Nat)^4 = 16 by decide,mul_assoc]
  calc
    discreteMesh data = 2 + 4*(data.lipschitz.numerator.natAbs * data.epsilon.denominator) := by
      unfold discreteMesh
      ring
    _ < 16*(2^a * 2^b) := by omega

theorem discreteCost_fits (data : InstanceData) :
    2*data.epsilon.denominator < 2^(coordinateTicks data).length := by
  let a := (magnitudeWidth data.lipschitz.numerator.natAbs).length
  let b := (magnitudeWidth data.epsilon.denominator).length
  have right : data.epsilon.denominator < 2^b := fitsMagnitude _
  have left : 1 ≤ (2 : Nat)^a := Nat.two_pow_pos _
  have product : 2^b ≤ (2 : Nat)^a * 2^b := by
    simpa only [one_mul] using Nat.mul_le_mul_right (2^b) left
  have width : (coordinateTicks data).length = 4+a+b := by
    simp only [coordinateTicks,List.length_append,List.length_cons,List.length_nil,a,b]
  rw [width]
  rw [pow_add,pow_add,show (2 : Nat)^4 = 16 by decide,mul_assoc]
  omega

def gridRational (m k : Nat) : Rational := (⟨Int.ofNat (min m k),m⟩ : Rational).normalize

theorem gridRational_toRat (m k : Nat) : (gridRational m k).toRat = ((min m k : Nat) : Rat) / m := by
  rw [gridRational,Rational.normalize_toRat,Rational.toRat_eq_div]
  change (((min m k : Nat) : Int) : Rat) / m = _
  simp only [Int.cast_natCast]

theorem gridRational_inUnit (m k : Nat) (positive : 0 < m) : inUnit (gridRational m k) = true := by
  rw [inUnit_iff]
  refine ⟨Rational.normalize_valid _,?_,?_⟩ <;> rw [gridRational_toRat]
  · exact div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have pos : (0 : Rat) < m := by exact_mod_cast positive
    apply (div_le_iff₀ pos).mpr
    simp only [one_mul]
    exact_mod_cast min_le_left m k

def pointOnDiscreteMesh (input : InstanceData × Bits) : RationalPoint :=
  let (data,bits) := input
  let width := coordinateTicks data
  let m := discreteMesh data
  let indices := readSlots (width,[(),(),()],bits)
  ⟨gridRational m (indices[0]?.getD 0),gridRational m (indices[1]?.getD 0),gridRational m (indices[2]?.getD 0)⟩

theorem pointOnDiscreteMesh_inCube (data : InstanceData) (bits : Bits) :
    (pointOnDiscreteMesh (data,bits)).inCube = true := by
  simp [pointOnDiscreteMesh,RationalPoint.inCube,gridRational_inUnit,discreteMesh_positive]

def roundPointIndices (input : InstanceData × RationalPoint) : List Nat :=
  let (data,p) := input
  let m := discreteMesh data
  [roundCoordinate (m,p.x),roundCoordinate (m,p.y),roundCoordinate (m,p.z)]

def roundPointBits (input : InstanceData × RationalPoint) : Bits :=
  writeSlots (coordinateTicks input.1,roundPointIndices input)

theorem roundCoordinate_bounds (m : Nat) (positive : 0 < m) (p : Rational)
    (unit : inUnit p = true) :
    roundCoordinate (m,p) ≤ m ∧
      0 ≤ p.toRat - (gridRational m (roundCoordinate (m,p))).toRat ∧
      p.toRat - (gridRational m (roundCoordinate (m,p))).toRat ≤ 1 / (m : Rat) := by
  let t := p.toRat
  let a := t * (m : Rat)
  let k := roundCoordinate (m,p)
  have den : (0 : Rat) < m := by exact_mod_cast positive
  have inside := (inUnit_iff p).mp unit
  have scaledNonneg : 0 ≤ a := mul_nonneg inside.2.1 den.le
  have scaledUpper : a ≤ (m : Rat) := by
    simpa only [one_mul] using mul_le_mul_of_nonneg_right inside.2.2 den.le
  have lower : (a.floor : Rat) ≤ a := Rat.floor_le _
  have upper : a < (a.floor : Rat) + 1 := by
    simpa only [Int.cast_add,Int.cast_one] using Rat.lt_floor_add_one a
  have floorNonneg : 0 ≤ a.floor := (Rat.le_floor_iff).mpr (by simpa only [Int.cast_zero] using scaledNonneg)
  have kInt : (k : Int) = a.floor := by
    exact (congrArg Int.ofNat (roundCoordinate_eq m p)).trans (Int.toNat_of_nonneg floorNonneg)
  have kRat : (k : Rat) = (a.floor : Rat) := by exact_mod_cast kInt
  have kLe : k ≤ m := by
    have : (k : Rat) ≤ m := kRat ▸ lower.trans scaledUpper
    exact_mod_cast this
  have grid : (gridRational m k).toRat = (k : Rat) / m := by
    rw [gridRational_toRat,min_eq_right kLe]
  refine ⟨kLe,?_,?_⟩
  · rw [show gridRational m (roundCoordinate (m,p)) = gridRational m k from rfl,grid,sub_nonneg,div_le_iff₀ den,kRat]
    exact lower
  · rw [show gridRational m (roundCoordinate (m,p)) = gridRational m k from rfl,grid]
    change t - (k : Rat)/m ≤ _
    have numerator : a - (k : Rat) ≤ 1 := by rw [kRat]; linarith
    calc
      t - (k : Rat)/m = (a - (k : Rat))/m := by rw [sub_div,mul_div_cancel_right₀ _ den.ne']
      _ ≤ 1 / (m : Rat) := div_le_div_of_nonneg_right numerator den.le

theorem roundPointBounds (data : InstanceData) (p : RationalPoint) (unit : p.inCube = true) :
    let rounded := pointOnDiscreteMesh (data,roundPointBits (data,p))
    squaredDistance rounded.toPoint p.toPoint ≤ 3 * (1 / (discreteMesh data : Rat))^2 := by
  let m := discreteMesh data
  let width := coordinateTicks data
  have positive := discreteMesh_positive data
  simp only [RationalPoint.inCube,Bool.and_eq_true] at unit
  have x := roundCoordinate_bounds m positive p.x unit.1.1
  have y := roundCoordinate_bounds m positive p.y unit.1.2
  have z := roundCoordinate_bounds m positive p.z unit.2
  have decode :
      readSlots (width,[(),(),()],roundPointBits (data,p)) = roundPointIndices (data,p) := by
    rw [roundPointBits,readSlots_eq,writeSlots_eq]
    change decodeSlots width.length (roundPointIndices (data,p)).length
      (encodeSlots width.length (roundPointIndices (data,p))) = roundPointIndices (data,p)
    apply decodeSlots_encodeSlots
    intro k present
    simp only [roundPointIndices,List.mem_cons,List.mem_nil_iff,or_false] at present
    have enough := discreteMesh_fits data
    rcases present with rfl | rfl | rfl
    · exact x.1.trans_lt enough
    · exact y.1.trans_lt enough
    · exact z.1.trans_lt enough
  have each (t : Rational) (ready : inUnit t = true) :
      ((gridRational m (roundCoordinate (m,t))).toRat - t.toRat)^2 ≤ (1 / (m : Rat))^2 := by
    have diff := (roundCoordinate_bounds m positive t ready).2
    rw [← neg_sub,neg_sq]
    exact pow_le_pow_left₀ diff.1 diff.2 2
  let decoded := readSlots (width,[(),(),()],roundPointBits (data,p))
  change squaredDistance (RationalPoint.mk
    (gridRational m (decoded[0]?.getD 0)) (gridRational m (decoded[1]?.getD 0))
    (gridRational m (decoded[2]?.getD 0))).toPoint p.toPoint ≤ _
  rw [show decoded = roundPointIndices (data,p) from decode]
  change ((gridRational m (roundCoordinate (m,p.x))).toRat - p.x.toRat)^2 +
    ((gridRational m (roundCoordinate (m,p.y))).toRat - p.y.toRat)^2 +
    ((gridRational m (roundCoordinate (m,p.z))).toRat - p.z.toRat)^2 ≤ 3*(1/(m : Rat))^2
  linarith [each p.x unit.1.1,each p.y unit.1.2,each p.z unit.2]

ptime_compile discreteMesh
ptime_compile coordinateTicks
ptime_compile discreteVertexAxes
ptime_compile pointOnDiscreteMesh
ptime_compile roundPointBits

end TFNP.ContinuousLocalOpt
