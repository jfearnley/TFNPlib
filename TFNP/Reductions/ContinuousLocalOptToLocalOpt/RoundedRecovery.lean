import TFNP.Reductions.ContinuousLocalOptToLocalOpt.MeshWitnessSize

/-! # Recovery from an optimum of the rounded continuous instance -/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit

def roundedUpdate (input : InstanceData × Bits) : Bits :=
  let (data,bits) := input
  roundPointBits (data,updateValue data (pointOnDiscreteMesh (data,bits)))

def roundedCost (input : InstanceData × Bits) : Nat :=
  let (data,bits) := input
  (integerCost (data.epsilon,potentialValue data (pointOnDiscreteMesh (data,bits)))).toNat

theorem roundedCost_floor (data : InstanceData) (bits : Bits) (epsValid : data.epsilon.valid = true)
    (epsNum : 0 < data.epsilon.numerator) :
    (roundedCost (data,bits) : Int) =
      floorCost (data.epsilon.toRat/2) (potentialValue data (pointOnDiscreteMesh (data,bits))).toRat := by
  let p := pointOnDiscreteMesh (data,bits)
  let value := potentialValue data p
  have potential := (inUnit_iff value).mp (potentialValue_inUnit data p)
  have den := ((Rational.valid_iff _).mp epsValid).1
  have eq := integerCost_eq data.epsilon value epsNum den ((Rational.valid_iff _).mp potential.1).1
  have eps : 0 < data.epsilon.toRat := by
    rw [← Rat.num_pos,(Rational.fields_of_valid _ epsValid).1]
    exact epsNum
  have nonnegative : 0 ≤ floorCost (data.epsilon.toRat/2) value.toRat := by
    apply (Rat.le_floor_iff).mpr
    simp only [Int.cast_zero]
    exact div_nonneg potential.2.1 (by positivity)
  change ((integerCost (data.epsilon,value)).toNat : Int) = _
  rw [eq,Int.toNat_of_nonneg nonnegative]

theorem roundedCost_bound (data : InstanceData) (bits : Bits) (epsValid : data.epsilon.valid = true)
    (epsNum : 0 < data.epsilon.numerator) : roundedCost (data,bits) ≤ 2*data.epsilon.denominator := by
  let v := potentialValue data (pointOnDiscreteMesh (data,bits))
  have eq := roundedCost_floor data bits epsValid epsNum
  have upper := Rat.floor_le (v.toRat / (data.epsilon.toRat/2))
  change ((floorCost (data.epsilon.toRat/2) v.toRat : Int) : Rat) ≤ _ at upper
  rw [← eq,Int.cast_natCast] at upper
  have unit := ((inUnit_iff v).mp (potentialValue_inUnit data _)).2.2
  have denNat := ((Rational.valid_iff _).mp epsValid).1
  have den : (0 : Rat) < data.epsilon.denominator := by exact_mod_cast denNat
  have num : (1 : Rat) ≤ data.epsilon.numerator := by
    exact_mod_cast (show (1 : Int) ≤ data.epsilon.numerator by omega)
  have half : 0 < data.epsilon.toRat/2 := by
    rw [Rational.toRat_eq_div]
    exact div_pos (div_pos (by linarith) den) (by norm_num)
  have factor : (2*(data.epsilon.denominator : Rat)) * (data.epsilon.toRat/2) =
      data.epsilon.numerator := by
    rw [Rational.toRat_eq_div]
    field_simp
  have le : v.toRat / (data.epsilon.toRat/2) ≤ 2*(data.epsilon.denominator : Rat) := by
    apply (div_le_iff₀ half).mpr
    rw [factor]
    exact unit.trans num
  exact_mod_cast upper.trans le

theorem roundedOptimum_witness (data : InstanceData) (bits : Bits) (dataValid : data.valid = true)
    (optimal : roundedCost (data,bits) ≤ roundedCost (data,roundedUpdate (data,bits))) :
    let p := pointOnDiscreteMesh (data,bits)
    let q := updateValue data p
    let r := pointOnDiscreteMesh (data,roundedUpdate (data,bits))
    (potentialValue data p).toRat - data.epsilon.toRat ≤ (potentialValue data q).toRat ∨
      data.lipschitz.toRat^2 * squaredDistance r.toPoint q.toPoint <
        ((potentialValue data r).toRat - (potentialValue data q).toRat)^2 := by
  let p := pointOnDiscreteMesh (data,bits)
  let q := updateValue data p
  let r := pointOnDiscreteMesh (data,roundedUpdate (data,bits))
  simp only [InstanceData.valid,Bool.and_eq_true,decide_eq_true_eq] at dataValid
  obtain ⟨⟨⟨⟨_,epsValid⟩,epsNum⟩,lipValid⟩,lipNum⟩ := dataValid
  have eps : 0 < data.epsilon.toRat := by
    rw [← Rat.num_pos,(Rational.fields_of_valid _ epsValid).1]
    exact epsNum
  have lip : 0 ≤ data.lipschitz.toRat := by
    rw [← Rat.num_nonneg,(Rational.fields_of_valid _ lipValid).1]
    exact lipNum
  have floor :
      floorCost (data.epsilon.toRat/2) (potentialValue data p).toRat ≤
        floorCost (data.epsilon.toRat/2) (potentialValue data r).toRat := by
    rw [← roundedCost_floor data bits epsValid epsNum,
      ← roundedCost_floor data (roundedUpdate (data,bits)) epsValid epsNum]
    exact_mod_cast optimal
  exact rounded_cost_witness (discreteMesh_positive data) data.epsilon.toRat data.lipschitz.toRat
    eps lip (discreteMesh_bound data epsValid lipValid eps lip)
    (potentialValue data p).toRat (potentialValue data r).toRat (potentialValue data q).toRat
    (squaredDistance r.toPoint q.toPoint) (roundPointBounds data q (updateCube data p)) floor

end TFNP.ContinuousLocalOpt

namespace TFNP.ContinuousLocalOpt

open RationalCircuit

def roundedAnswer (input : Instance × Bits) : Answer :=
  let (x,bits) := input
  if !x.valid then .invalidInstance
  else
    let p := pointOnDiscreteMesh (x.data,bits)
    let q := updateValue x.data p
    let r := pointOnDiscreteMesh (x.data,roundedUpdate (x.data,bits))
    if ((potentialValue x.data p).subRaw x.data.epsilon).le (potentialValue x.data q) then
      optimumOn x.data p
    else potentialViolationOn x.data r q

theorem roundedAnswer_correct (x : Instance) (valid : x.valid = true) (bits : Bits)
    (optimal : roundedCost (x.data,bits) ≤ roundedCost (x.data,roundedUpdate (x.data,bits))) :
    IsSolution x (roundedAnswer (x,bits)) := by
  let p := pointOnDiscreteMesh (x.data,bits)
  let q := updateValue x.data p
  let r := pointOnDiscreteMesh (x.data,roundedUpdate (x.data,bits))
  have pointCube := pointOnDiscreteMesh_inCube x.data bits
  have nextCube := updateCube x.data p
  have roundedCube := pointOnDiscreteMesh_inCube x.data (roundedUpdate (x.data,bits))
  have dataValid := valid
  simp only [Instance.valid,Bool.and_eq_true] at dataValid
  have sourceValid := dataValid.1.1
  have epsilonValid := sourceValid
  simp only [InstanceData.valid,Bool.and_eq_true] at epsilonValid
  have epsDen := ((Rational.valid_iff _).mp epsilonValid.1.1.1.2).1
  have xDen : 0 < (potentialValue x.data p).denominator :=
    ((Rational.valid_iff _).mp ((inUnit_iff _).mp (potentialValue_inUnit _ _)).1).1
  have qDen : 0 < (potentialValue x.data q).denominator :=
    ((Rational.valid_iff _).mp ((inUnit_iff _).mp (potentialValue_inUnit _ _)).1).1
  have decision :
      ((potentialValue x.data p).subRaw x.data.epsilon).le (potentialValue x.data q) = true ↔
        (potentialValue x.data p).toRat - x.data.epsilon.toRat ≤ (potentialValue x.data q).toRat := by
    rw [Rational.le_iff_of_pos (Rational.subRaw_pos xDen epsDen) qDen,Rational.subRaw_toRat xDen epsDen]
  have existence := roundedOptimum_witness x.data bits sourceValid optimal
  have lengths := roundedAnswers_size x valid
  change IsSolution x (if !x.valid then .invalidInstance else
    if ((potentialValue x.data p).subRaw x.data.epsilon).le (potentialValue x.data q) then
      optimumOn x.data p else potentialViolationOn x.data r q)
  simp only [valid,Bool.not_true,Bool.false_eq_true,↓reduceIte]
  split
  · rename_i checked
    have holds := optimumOn_checked _ sourceValid p pointCube (decision.mp checked)
    have size := lengths.1 p pointCube (pointOnDiscreteMesh_encodedLength x bits)
    change (x.valid && decide (_ ≤ x.cutoff) && check (x.data,_)) = true
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨valid,size⟩,holds⟩
  · rename_i failed
    have violation := existence.resolve_left (fun h => failed (decision.mpr h))
    have holds := potentialViolationOn_checked _ sourceValid r q roundedCube nextCube violation
    have size := lengths.2.1 p r pointCube roundedCube (pointOnDiscreteMesh_encodedLength x bits)
      (pointOnDiscreteMesh_encodedLength x (roundedUpdate (x.data,bits)))
    change (x.valid && decide (_ ≤ x.cutoff) && check (x.data,_)) = true
    rw [Bool.and_eq_true,Bool.and_eq_true,decide_eq_true_eq]
    exact ⟨⟨valid,size⟩,holds⟩

end TFNP.ContinuousLocalOpt
