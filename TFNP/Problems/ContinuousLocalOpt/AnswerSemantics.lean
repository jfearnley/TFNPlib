import TFNP.Problems.ContinuousLocalOpt.BoundedTotality

/-! # Accepted answers for a Lipschitz continuous local search instance -/

namespace TFNP.ContinuousLocalOpt

private theorem positivePotential (x : InstanceData) (p : RationalPoint) :
    0 < (potentialValue x p).denominator := by
  have unit := potentialValue_inUnit x p
  exact ((Rational.valid_iff _).mp ((inUnit_iff _).mp unit).1).1

private theorem positiveEpsilon (x : InstanceData) (valid : x.valid = true) : 0 < x.epsilon.denominator := by
  simp only [InstanceData.valid,Bool.and_eq_true] at valid
  exact ((Rational.valid_iff _).mp valid.1.1.1.2).1

private theorem positiveLipschitz (x : InstanceData) (valid : x.valid = true) : 0 < x.lipschitz.denominator := by
  simp only [InstanceData.valid,Bool.and_eq_true] at valid
  exact ((Rational.valid_iff _).mp valid.1.2).1

private theorem potentialViolation_sound (x : InstanceData) (p q : RationalPoint) (pv qv : List Rational)
    (accepted : check (x,.potentialViolation p q pv qv) = true) :
    p.inCube = true ∧ q.inCube = true ∧ x.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint <
      ((potentialValue x p).toRat-(potentialValue x q).toRat)^2 := by
  simp only [check,Bool.and_eq_true,Bool.not_eq_true'] at accepted
  obtain ⟨⟨⟨⟨⟨valid,pCube⟩,qCube⟩,left⟩,right⟩,test⟩ := accepted
  obtain rfl := checkPotential_exact left
  obtain rfl := checkPotential_exact right
  refine ⟨pCube,qCube,?_⟩
  have h := Rational.subRaw_pos (positivePotential x p) (positivePotential x q)
  have a := Rational.mulRaw_pos h h
  have lip := positiveLipschitz x valid
  obtain ⟨near,nearEq⟩ := squaredDistanceRaw_correct (RationalPoint.inCube_positive pCube) (RationalPoint.inCube_positive qCube)
  have b := Rational.mulRaw_pos (Rational.mulRaw_pos lip lip) near
  let delta := squareRaw ((potentialValue x p).subRaw (potentialValue x q))
  let distance := (squareRaw x.lipschitz).mulRaw (squaredDistanceRaw p q)
  have forbid : delta.le distance ≠ true := Bool.eq_false_iff.mp test
  have gap : distance.toRat < delta.toRat := lt_of_not_ge fun le => forbid ((Rational.le_iff_of_pos a b).mpr le)
  dsimp only [delta,distance] at gap
  simpa only [squareRaw,Rational.mulRaw_toRat,Rational.subRaw_toRat (positivePotential x p) (positivePotential x q),
    nearEq,pow_two] using gap

private theorem updateViolation_sound (x : InstanceData) (p q : RationalPoint) (pv qv : List Rational)
    (accepted : check (x,.updateViolation p q pv qv) = true) :
    p.inCube = true ∧ q.inCube = true ∧ x.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint <
      squaredDistance (updateValue x p).toPoint (updateValue x q).toPoint := by
  simp only [check,Bool.and_eq_true] at accepted
  obtain ⟨⟨⟨⟨⟨valid,pCube⟩,qCube⟩,left⟩,right⟩,test⟩ := accepted
  obtain rfl := checkUpdate_exact left
  obtain rfl := checkUpdate_exact right
  exact ⟨pCube,qCube,(exceedsUpdateLipschitz_iff x.lipschitz p q _ _ (positiveLipschitz x valid)
    pCube qCube (updateCube x p) (updateCube x q)).mp test⟩

theorem acceptedLipschitzOptimum (x : Instance) (valid : x.valid = true)
    (potentialLip : ∀ p q : RationalPoint, p.inCube = true → q.inCube = true →
      ((potentialValue x.data p).toRat-(potentialValue x.data q).toRat)^2 ≤
        x.data.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint)
    (updateLip : ∀ p q : RationalPoint, p.inCube = true → q.inCube = true →
      squaredDistance (updateValue x.data p).toPoint (updateValue x.data q).toPoint ≤
        x.data.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint)
    (a : Answer) (accepted : IsSolution x a) : ∃ p, a = optimumOn x.data p ∧ p.inCube = true ∧
      (potentialValue x.data p).toRat - x.data.epsilon.toRat ≤ (potentialValue x.data (updateValue x.data p)).toRat := by
  cases a with
  | invalidInstance => simp [IsSolution,checkBounded,valid] at accepted
  | potentialViolation p q pv qv =>
    have model : check (x.data,.potentialViolation p q pv qv) = true := (Bool.and_eq_true_iff.mp accepted).2
    obtain ⟨pCube,qCube,violation⟩ := potentialViolation_sound x.data p q pv qv model
    exact False.elim (violation.not_ge (potentialLip p q pCube qCube))
  | updateViolation p q pv qv =>
    have model : check (x.data,.updateViolation p q pv qv) = true := (Bool.and_eq_true_iff.mp accepted).2
    obtain ⟨pCube,qCube,violation⟩ := updateViolation_sound x.data p q pv qv model
    exact False.elim (violation.not_ge (updateLip p q pCube qCube))
  | optimum p pv up pu =>
    have model : check (x.data,.optimum p pv up pu) = true := (Bool.and_eq_true_iff.mp accepted).2
    simp only [check,Bool.and_eq_true] at model
    obtain ⟨⟨⟨⟨⟨baseValid,cube⟩,before⟩,after⟩,last⟩,test⟩ := model
    obtain rfl := checkPotential_exact before
    obtain rfl := checkUpdate_exact after
    obtain rfl := checkPotential_exact last
    let q := updateValue x.data p
    have haveTime : ((potentialValue x.data p).subRaw x.data.epsilon).le (potentialValue x.data q) = true := test
    have bound := (Rational.le_iff_of_pos (Rational.subRaw_pos (positivePotential x.data p) (positiveEpsilon x.data baseValid))
      (positivePotential x.data q)).mp haveTime
    rw [Rational.subRaw_toRat (positivePotential x.data p) (positiveEpsilon x.data baseValid)] at bound
    exact ⟨p,rfl,cube,bound⟩

end TFNP.ContinuousLocalOpt
