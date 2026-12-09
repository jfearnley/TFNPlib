import TFNP.Problems.ContinuousLocalOpt.Model
import TFNP.Data.Circuit.RationalTrace.Values

/-!
# Totality of the continuous search relation

The finite-grid argument supplies an actual local-optimum or
potential-violation witness, including the exact evaluation traces.
The arithmetic precision bounds are used separately when assigning an
encoded-length cutoff to these witnesses.
-/

namespace TFNP.ContinuousLocalOpt

open RationalCircuit (Circuit)

private def fromRat (r : Rat) : Rational := ⟨r.num, r.den⟩

@[simp] private theorem fromRat_value (r : Rat) : (fromRat r).toRat = r := Rat.mkRat_self _

private theorem fromRat_valid (r : Rat) : (fromRat r).valid = true :=
  (Rational.valid_iff _).mpr ⟨r.den_pos, Nat.coprime_iff_gcd_eq_one.mp r.reduced⟩

private theorem fromRat_roundtrip (r : Rational) (valid : r.valid = true) :
    fromRat r.toRat = r := by
  obtain ⟨n, d⟩ := Rational.fields_of_valid r valid
  cases r
  exact congrArg₂ Rational.mk n d

def fromPoint (p : Point) : RationalPoint :=
  ⟨fromRat (p 0), fromRat (p 1), fromRat (p 2)⟩

@[simp] private theorem fromPoint_value (p : Point) : (fromPoint p).toPoint = p := by
  funext i
  have choice : i = 0 ∨ i = 1 ∨ i = 2 := by
    have : i.val = 0 ∨ i.val = 1 ∨ i.val = 2 := by have := i.isLt; omega
    exact this.imp Fin.ext (fun h => h.imp Fin.ext Fin.ext)
  rcases choice with rfl | rfl | rfl <;> simp [fromPoint, RationalPoint.toPoint]

theorem fromPoint_inCube (p : Point) (valid : InCube p) : (fromPoint p).inCube = true := by
  simp only [RationalPoint.inCube, Bool.and_eq_true, fromPoint, inUnit_iff, fromRat_value]
  exact ⟨⟨⟨fromRat_valid _, valid 0⟩, ⟨fromRat_valid _, valid 1⟩⟩, ⟨fromRat_valid _, valid 2⟩⟩

theorem fromPoint_roundtrip (r : RationalPoint) (valid : r.inCube = true) :
    fromPoint r.toPoint = r := by
  simp only [RationalPoint.inCube, Bool.and_eq_true, inUnit_iff] at valid
  cases r with
  | mk x y z =>
    simp [fromPoint, RationalPoint.toPoint, fromRat_roundtrip x valid.1.1.1,
      fromRat_roundtrip y valid.1.2.1, fromRat_roundtrip z valid.2.1]

private theorem output_inUnit (c : Circuit) (ports : List Rational) (i : Nat) :
    inUnit (onOutput c (c.evaluate ports) i) = true := by
  let q := RationalCircuit.read (c.evaluate ports) (c.outputs[i]?.getD 0)
  have valid : q.valid = true := c.evaluated_read_valid _ _
  have value := clamp_eq ((Rational.valid_iff q).mp valid).1
  change inUnit (clamp q) = true
  rw [inUnit_iff, value]
  exact ⟨clamp_valid valid, le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

def potentialValue (x : InstanceData) (p : RationalPoint) : Rational :=
  x.potentialAt (x.potential.evaluate p.coordinates)

theorem potentialValue_inUnit (x : InstanceData) (p : RationalPoint) : inUnit (potentialValue x p) = true :=
  output_inUnit x.potential p.coordinates 0

def updateValue (x : InstanceData) (p : RationalPoint) : RationalPoint :=
  x.updateAt (x.update.evaluate p.coordinates)

theorem updateCube (x : InstanceData) (p : RationalPoint) : (updateValue x p).inCube = true := by
  simp only [updateValue, RationalPoint.inCube, InstanceData.updateAt, Bool.and_eq_true]
  exact ⟨⟨output_inUnit _ _ _, output_inUnit _ _ _⟩, output_inUnit _ _ _⟩

private theorem inCube_coordinates {p : RationalPoint} (h : p.inCube = true) :
    p.coordinates.all Rational.valid = true := by
  simp only [RationalPoint.inCube, Bool.and_eq_true, inUnit_iff] at h
  simp [RationalPoint.coordinates, h.1.1.1, h.1.2.1, h.2.1]

private theorem potentialCheck (x : InstanceData) (p : RationalPoint)
    (valid : x.potential.valid = true) (width : x.potential.inputs.length = 3) (cube : p.inCube = true) :
    checkPotential x p (x.potential.evaluate p.coordinates) = true :=
  RationalCircuit.checkTrace_evaluate _ _ valid width (inCube_coordinates cube)

private theorem updateCheck (x : InstanceData) (p : RationalPoint)
    (valid : x.update.valid = true) (width : x.update.inputs.length = 3) (cube : p.inCube = true) :
    checkUpdate x p (x.update.evaluate p.coordinates) = true :=
  RationalCircuit.checkTrace_evaluate _ _ valid width (inCube_coordinates cube)

private theorem epsilon_positive (x : InstanceData) (valid : x.epsilon.valid = true)
    (numerator : 0 < x.epsilon.numerator) : 0 < x.epsilon.toRat := by
  rw [← Rat.num_pos, (Rational.fields_of_valid x.epsilon valid).1]
  exact numerator

private theorem lipschitz_nonneg (x : InstanceData) (valid : x.lipschitz.valid = true)
    (numerator : 0 ≤ x.lipschitz.numerator) : 0 ≤ x.lipschitz.toRat := by
  rw [← Rat.num_nonneg, (Rational.fields_of_valid x.lipschitz valid).1]
  exact numerator

abbrev GridIndex (x : InstanceData) :=
  Fin 3 → Fin (meshDenominator x.epsilon.toRat x.lipschitz.toRat + 1)

def gridCandidate (x : InstanceData) (i : GridIndex x) : RationalPoint :=
  fromPoint (gridPoint _ i)

def optimumOn (x : InstanceData) (p : RationalPoint) : AnswerData :=
  let q := updateValue x p
  .optimum p (x.potential.evaluate p.coordinates) (x.update.evaluate p.coordinates)
    (x.potential.evaluate q.coordinates)

def potentialViolationOn (x : InstanceData) (p q : RationalPoint) : AnswerData :=
  .potentialViolation p q (x.potential.evaluate p.coordinates) (x.potential.evaluate q.coordinates)

def updateViolationOn (x : InstanceData) (p q : RationalPoint) : AnswerData :=
  .updateViolation p q (x.update.evaluate p.coordinates) (x.update.evaluate q.coordinates)

def exceedsUpdateLipschitz (L : Rational) (p q fp fq : RationalPoint) : Bool :=
  !(squaredDistanceRaw fp fq).le ((squareRaw L).mulRaw (squaredDistanceRaw p q))

theorem exceedsUpdateLipschitz_iff (L : Rational) (p q fp fq : RationalPoint)
    (lipPos : 0 < L.denominator) (pCube : p.inCube = true) (qCube : q.inCube = true)
    (fpCube : fp.inCube = true) (fqCube : fq.inCube = true) :
    exceedsUpdateLipschitz L p q fp fq = true ↔
      L.toRat^2 * squaredDistance p.toPoint q.toPoint < squaredDistance fp.toPoint fq.toPoint := by
  obtain ⟨inputPos,inputEq⟩ := squaredDistanceRaw_correct
    (RationalPoint.inCube_positive pCube) (RationalPoint.inCube_positive qCube)
  obtain ⟨updatePos,updateEq⟩ := squaredDistanceRaw_correct
    (RationalPoint.inCube_positive fpCube) (RationalPoint.inCube_positive fqCube)
  have productPos : 0 < ((squareRaw L).mulRaw (squaredDistanceRaw p q)).denominator :=
    Rational.mulRaw_pos (Rational.mulRaw_pos lipPos lipPos) inputPos
  unfold exceedsUpdateLipschitz
  rw [Bool.not_eq_true',← Bool.not_eq_true, Rational.le_iff_of_pos updatePos productPos,
    not_le,updateEq,Rational.mulRaw_toRat,inputEq,squareRaw,Rational.mulRaw_toRat,pow_two]

theorem updateViolationOn_checked (x : InstanceData) (valid : x.valid = true)
    (p q : RationalPoint) (pCube : p.inCube = true) (qCube : q.inCube = true)
    (violation : x.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint <
      squaredDistance (updateValue x p).toPoint (updateValue x q).toPoint) :
    check (x,updateViolationOn x p q) = true := by
  have facts := valid
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at facts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨_,updateValid⟩,_⟩,_⟩,updateWidth⟩,_⟩,_⟩,_⟩,lipValid⟩,_⟩ := facts
  have lipPos := ((Rational.valid_iff _).mp lipValid).1
  have compare := (exceedsUpdateLipschitz_iff x.lipschitz p q _ _ lipPos pCube qCube
    (updateCube x p) (updateCube x q)).mpr violation
  change (x.valid && p.inCube && q.inCube && checkUpdate x p _ && checkUpdate x q _ &&
    exceedsUpdateLipschitz x.lipschitz p q (updateValue x p) (updateValue x q)) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨valid,pCube⟩,qCube⟩,updateCheck x p updateValid updateWidth pCube⟩,
    updateCheck x q updateValid updateWidth qCube⟩,compare⟩

theorem optimumOn_checked (x : InstanceData) (valid : x.valid = true)
    (p : RationalPoint) (cube : p.inCube = true)
    (optimum : (potentialValue x p).toRat - x.epsilon.toRat ≤ (potentialValue x (updateValue x p)).toRat) :
    check (x,optimumOn x p) = true := by
  let q := updateValue x p
  have facts := valid
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at facts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨potentialValid,updateValid⟩,potentialWidth⟩,_⟩,updateWidth⟩,
    _⟩,epsValid⟩,_⟩,_⟩,_⟩ := facts
  have qCube := updateCube x p
  have pPos : 0 < (potentialValue x p).denominator := ((Rational.valid_iff _).mp ((inUnit_iff _).mp
    (output_inUnit x.potential p.coordinates 0)).1).1
  have qPos : 0 < (potentialValue x q).denominator := ((Rational.valid_iff _).mp ((inUnit_iff _).mp
    (output_inUnit x.potential q.coordinates 0)).1).1
  have epsPos := ((Rational.valid_iff _).mp epsValid).1
  have gap := (Rational.le_iff_of_pos (Rational.subRaw_pos pPos epsPos) qPos).mpr (by
    rw [Rational.subRaw_toRat pPos epsPos]
    exact optimum)
  change (x.valid && p.inCube && checkPotential x p _ && checkUpdate x p _ &&
    checkPotential x q _ && ((potentialValue x p).subRaw x.epsilon).le (potentialValue x q)) = true
  simp only [Bool.and_eq_true]
  exact ⟨⟨⟨⟨⟨valid,cube⟩,potentialCheck x p potentialValid potentialWidth cube⟩,
    updateCheck x p updateValid updateWidth cube⟩,potentialCheck x q potentialValid potentialWidth qCube⟩,gap⟩

theorem potentialViolationOn_checked (x : InstanceData) (valid : x.valid = true)
    (p q : RationalPoint) (pCube : p.inCube = true) (qCube : q.inCube = true)
    (violation : x.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint <
      ((potentialValue x p).toRat - (potentialValue x q).toRat)^2) :
    check (x,potentialViolationOn x p q) = true := by
  have facts := valid
  simp only [InstanceData.valid,Bool.and_eq_true,beq_iff_eq] at facts
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨⟨potentialValid,_⟩,potentialWidth⟩,_⟩,_⟩,_⟩,_⟩,_⟩,lipValid⟩,_⟩ := facts
  have pPos : 0 < (potentialValue x p).denominator := ((Rational.valid_iff _).mp ((inUnit_iff _).mp
    (output_inUnit x.potential p.coordinates 0)).1).1
  have qPos : 0 < (potentialValue x q).denominator := ((Rational.valid_iff _).mp ((inUnit_iff _).mp
    (output_inUnit x.potential q.coordinates 0)).1).1
  have lipPos := ((Rational.valid_iff _).mp lipValid).1
  let delta := squareRaw ((potentialValue x p).subRaw (potentialValue x q))
  let distance := (squareRaw x.lipschitz).mulRaw (squaredDistanceRaw p q)
  obtain ⟨rawPos,rawEq⟩ := squaredDistanceRaw_correct
    (RationalPoint.inCube_positive pCube) (RationalPoint.inCube_positive qCube)
  have compare : delta.le distance = false := by
    apply Bool.eq_false_iff.mpr
    intro test
    have sub := Rational.subRaw_pos pPos qPos
    have left := Rational.mulRaw_pos sub sub
    have right := Rational.mulRaw_pos (Rational.mulRaw_pos lipPos lipPos) rawPos
    have le := (Rational.le_iff_of_pos left right).mp test
    have wrong : ((potentialValue x p).toRat - (potentialValue x q).toRat)^2 ≤
        x.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint := by
      have lhs : delta.toRat = ((potentialValue x p).toRat - (potentialValue x q).toRat)^2 := by
        change (((potentialValue x p).subRaw (potentialValue x q)).mulRaw
          ((potentialValue x p).subRaw (potentialValue x q))).toRat = _
        rw [Rational.mulRaw_toRat,Rational.subRaw_toRat pPos qPos,pow_two]
      have rhs : distance.toRat = x.lipschitz.toRat^2 * squaredDistance p.toPoint q.toPoint := by
        simp only [distance,squareRaw,Rational.mulRaw_toRat,rawEq,pow_two]
      rw [← lhs,← rhs]
      exact le
    exact not_lt_of_ge wrong violation
  change (x.valid && p.inCube && q.inCube && checkPotential x p _ && checkPotential x q _ &&
    !(delta.le distance)) = true
  simp [valid,pCube,qCube,potentialCheck x p potentialValid potentialWidth pCube,
    potentialCheck x q potentialValid potentialWidth qCube,compare]

/-- Construct a model witness using either an optimum on the finite grid
or a violation between a grid point and an update of a grid point. -/
theorem exists_checked_with (x : InstanceData) (P : AnswerData → Prop)
    (invalid : P .invalidInstance)
    (optimal : ∀ i : GridIndex x, P (optimumOn x (gridCandidate x i)))
    (violating : ∀ i j : GridIndex x,
      P (potentialViolationOn x (gridCandidate x j) (updateValue x (gridCandidate x i)))) :
    ∃ a : AnswerData, check (x, a) = true ∧ P a := by
  by_cases valid : x.valid = true
  · have facts := valid
    simp only [InstanceData.valid, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at facts
    obtain ⟨⟨⟨⟨_, epsValid⟩, epsNum⟩, lipValid⟩, lipNum⟩ := facts
    have eps := epsilon_positive x epsValid epsNum
    have lip := lipschitz_nonneg x lipValid lipNum
    let potential : Point → Rat := fun t => (potentialValue x (fromPoint t)).toRat
    let update : Point → Point := fun t => (updateValue x (fromPoint t)).toPoint
    obtain ⟨point, h⟩ := grid_witness (meshDenominator_pos x.epsilon.toRat x.lipschitz.toRat)
      x.epsilon.toRat x.lipschitz.toRat eps lip (meshDenominator_bound _ _ eps lip) potential update
      (fun _ _ => RationalPoint.inCube_sound (updateCube _ _))
    let p := fromPoint (gridPoint _ point)
    let q := updateValue x p
    have pCube : p.inCube = true := fromPoint_inCube _ (gridPoint_inCube (meshDenominator_pos _ _) _)
    have qCube : q.inCube = true := updateCube _ _
    have rew : potential (update (gridPoint _ point)) = (potentialValue x q).toRat := by
      change (potentialValue x (fromPoint q.toPoint)).toRat = _
      rw [fromPoint_roundtrip q qCube]
    rcases h with stop | ⟨target, violation⟩
    · change (potentialValue x p).toRat - x.epsilon.toRat ≤ potential (update (gridPoint _ point)) at stop
      rw [rew] at stop
      exact ⟨optimumOn x p,optimumOn_checked x valid p pCube stop,optimal point⟩
    · let r := fromPoint (gridPoint _ target)
      have rCube : r.inCube = true := fromPoint_inCube _ (gridPoint_inCube (meshDenominator_pos _ _) _)
      have rPoint : r.toPoint = gridPoint _ target := fromPoint_value _
      change x.lipschitz.toRat ^ 2 * squaredDistance (gridPoint _ target) q.toPoint <
        ((potentialValue x r).toRat - potential (update (gridPoint _ point))) ^ 2 at violation
      rw [rew, ← rPoint] at violation
      exact ⟨potentialViolationOn x r q,potentialViolationOn_checked x valid r q rCube qCube violation,
        violating point target⟩
  · exact ⟨.invalidInstance, by simp [check, valid], invalid⟩

theorem exists_checked (x : InstanceData) : ∃ a : AnswerData, check (x, a) = true := by
  obtain ⟨a, checked, _⟩ := exists_checked_with x (fun _ => True) trivial (fun _ => trivial)
    (fun _ _ => trivial)
  exact ⟨a, checked⟩

end TFNP.ContinuousLocalOpt
