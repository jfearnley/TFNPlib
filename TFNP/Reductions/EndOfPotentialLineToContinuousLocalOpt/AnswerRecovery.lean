import TFNP.Problems.ContinuousLocalOpt.AnswerSemantics
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseLipschitz
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseQueryProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.StaircaseBinarySide

/-! # Recover EOPL answers from the normalized continuous problem -/

namespace TFNP.MeteredSubdivision

open EndOfPotentialLine ContinuousLocalOpt

def endpointIndex (input : Nat × Rational) : Nat :=
  let (side,r) := input
  (((side : ℤ)*r.numerator+16*(r.denominator : ℤ))/(32*r.denominator : Nat)).toNat

theorem endpointIndex_correct (side : Nat) (r : Rational) (positive : 0 < r.denominator) :
    endpointIndex (side,r) = nearestStaircaseAddress ((side : ℚ)*r.toRat) := by
  have form : ((side : ℚ)*r.toRat+16)/32 =
      (((side : ℤ)*r.numerator+16*(r.denominator : ℤ) : ℤ) : ℚ)/(32*r.denominator : Nat) := by
    rw [Rational.toRat_eq_div]
    push_cast
    have nonzero : (r.denominator : ℚ) ≠ 0 := by exact_mod_cast positive.ne'
    field_simp [nonzero]
  unfold endpointIndex nearestStaircaseAddress
  dsimp only
  rw [form,Rat.floor_intCast_div_natCast]

def recoverAtRational (input : EndOfPotentialLine.Instance × Rational) : Option EndOfPotentialLine.Answer :=
  let (x,coordinate) := input
  match queryDecode (x,endpointIndex (staircaseBinarySide x,coordinate)) with
  | none => none
  | some v => some (readIncreasingEndpoint x v.1)

theorem recoverAtRational_correct (x : EndOfPotentialLine.Instance) (r : Rational) (positive : 0 < r.denominator) :
    recoverAtRational (x,r) = decodeStaircaseEndpoint x ((staircaseSide x : ℚ)*r.toRat) := by
  unfold recoverAtRational decodeStaircaseEndpoint
  dsimp only
  rw [staircaseBinarySide_eq,← endpointIndex_correct _ _ positive,← queryDecode_correct]
  cases queryDecode (x,endpointIndex (staircaseSide x,r)) with
  | none => rfl
  | some v =>
    rcases v with ⟨bits,tag⟩
    cases tag <;> rfl

def recoverStaircaseAnswer (input : EndOfPotentialLine.Instance × ContinuousLocalOpt.Answer) :
    EndOfPotentialLine.Answer :=
  let (x,answer) := input
  match checkMeteredSource x with
  | some ready => ready
  | none =>
    match answer with
    | .optimum p _ _ _ => (recoverAtRational (x,p.x)).getD .invalidInstance
    | _ => .invalidInstance

/-- Evaluation requirements for the generated, well-formed arithmetic
circuits. Output clamping is included in the verifier's exact values. -/
structure RealizesStaircase (x : EndOfPotentialLine.Instance) (c : ContinuousLocalOpt.Instance) : Prop where
  valid : c.valid = true
  tolerance : c.data.epsilon.toRat = staircaseTolerance (staircaseSide x)
  lipschitz : c.data.lipschitz.toRat = staircaseLipschitz (staircaseSide x)
  potential : ∀ p : RationalPoint, p.inCube = true →
    (potentialValue c.data p).toRat = normalizedStaircasePotential x p.toPoint
  update : ∀ p : RationalPoint, p.inCube = true →
    (updateValue c.data p).toPoint = normalizedStaircaseUpdate x p.toPoint

theorem recoverStaircaseAnswer_correct (x : EndOfPotentialLine.Instance) (c : ContinuousLocalOpt.Instance)
    (realizes : checkMeteredSource x = none → RealizesStaircase x c)
    (answer : ContinuousLocalOpt.Answer) (accepted : ContinuousLocalOpt.IsSolution c answer) :
    EndOfPotentialLine.IsSolution x (recoverStaircaseAnswer (x,answer)) := by
  cases source : checkMeteredSource x with
  | some ready =>
    simpa only [recoverStaircaseAnswer,source] using checkMeteredSource_correct x ready source
  | none =>
    have valid : x.valid = true := by
      cases h : x.valid
      · simp [checkMeteredSource,h] at source
      · rfl
    have support := realizes source
    obtain ⟨p,rfl,cube,optimum⟩ := acceptedLipschitzOptimum c support.valid
      (fun a b aCube bCube => by
        rw [support.potential a aCube,support.potential b bCube,support.lipschitz]
        exact normalizedStaircasePotential_lipschitz x a.toPoint b.toPoint
          (RationalPoint.inCube_sound aCube) (RationalPoint.inCube_sound bCube))
      (fun a b aCube bCube => by
        rw [support.update a aCube,support.update b bCube,support.lipschitz]
        exact normalizedStaircaseUpdate_lipschitz x a.toPoint b.toPoint)
      answer accepted
    rw [support.potential p cube,support.tolerance,
      support.potential (updateValue c.data p) (updateCube c.data p),support.update p cube] at optimum
    obtain ⟨result,decoded,correct⟩ :=
      normalizedStaircase_recovers x valid source p.toPoint (RationalPoint.inCube_sound cube) optimum
    have raw := recoverAtRational_correct x p.x (RationalPoint.inCube_positive cube).1
    have first : p.toPoint 0 = p.x.toRat := rfl
    rw [first] at decoded
    rw [← raw] at decoded
    simpa only [recoverStaircaseAnswer,source,optimumOn,decoded,Option.getD_some] using correct

end TFNP.MeteredSubdivision
