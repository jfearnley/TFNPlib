import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaOracleProgram
import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.AnswerRecovery
import TFNP.Problems.QuadraticKKT.Semantics

/-! # Recover an EndOfPotentialLine answer from an inset coordinate -/

namespace TFNP.QuadraticKKT.StaircaseSmoothing

open EndOfPotentialLine MeteredSubdivision

def insetFraction (side : Nat) (coordinate : Rational) : Rational :=
  let r := smoothingRadiusDen side
  ⟨((side*r-2 : Nat) : Int)*coordinate.numerator+(coordinate.denominator : Int),
    side*r*coordinate.denominator⟩

def recoverQuadraticAnswer (input : EndOfPotentialLine.Instance × QuadraticKKT.Answer) :
    EndOfPotentialLine.Answer :=
  let (source,answer) := input
  match checkMeteredSource source with
  | some simple => simple
  | none =>
    match answer with
    | .point p =>
      let coordinate := RationalCircuit.read p 0
      (recoverAtRational (source,insetFraction (staircaseBinarySide source) coordinate)).getD .invalidInstance
    | .invalidInstance => .invalidInstance

theorem insetFraction_den_pos (side : Nat) (coordinate : Rational)
    (sidePos : 0 < side) (positive : 0 < coordinate.denominator) :
    0 < (insetFraction side coordinate).denominator := by
  dsimp only [insetFraction]
  unfold smoothingRadiusDen
  positivity

theorem insetFraction_correct (side : Nat) (coordinate : Rational)
    (sideBig : 2 ≤ side) (positive : 0 < coordinate.denominator) :
    (side : Rat)*(insetFraction side coordinate).toRat =
      let r := 1/(smoothingRadiusDen side : Rat)
      r+((side : Rat)-2*r)*coordinate.toRat := by
  let n := smoothingRadiusDen side
  have s : (0 : Rat) < side := by exact_mod_cast (show 0 < side by omega)
  have nPos : 0 < n := by unfold n smoothingRadiusDen; positivity
  have nr : (0 : Rat) < n := by exact_mod_cast nPos
  have p : (0 : Rat) < coordinate.denominator := by exact_mod_cast positive
  have room : 2 ≤ side*n := sideBig.trans (Nat.le_mul_of_pos_right side nPos)
  dsimp only [insetFraction]
  rw [Rational.toRat_eq_div,Rational.toRat_eq_div]
  rw [Nat.cast_sub (show 2 ≤ side*smoothingRadiusDen side from room)]
  push_cast
  field_simp [show (smoothingRadiusDen side : Rat) ≠ 0 from nr.ne']
  ring

/-- Once the hardness argument supplies a decodable endpoint at every
accepted point, the executable recovery map returns that answer. -/
theorem recoverQuadraticAnswer_correct (source : EndOfPotentialLine.Instance) (g : QuadraticKKT.Instance)
    (validQuadratic : g.valid = true) (nonempty : 0 < g.linear.length)
    (endpoint : checkMeteredSource source = none → ∀ p,
      QuadraticKKT.IsSolution g (.point p) →
      let side := staircaseSide source
      let r := 1/(smoothingRadiusDen side : Rat)
      let px := r+((side : Rat)-2*r)*(RationalCircuit.read p 0).toRat
      ∃ answer, decodeStaircaseEndpoint source px = some answer ∧ EndOfPotentialLine.IsSolution source answer)
    (answer : QuadraticKKT.Answer) (accepted : QuadraticKKT.IsSolution g answer) :
    EndOfPotentialLine.IsSolution source (recoverQuadraticAnswer (source,answer)) := by
  cases test : checkMeteredSource source with
  | some obvious =>
    simpa only [recoverQuadraticAnswer,test] using checkMeteredSource_correct source obvious test
  | none =>
    cases answer with
    | invalidInstance =>
      unfold QuadraticKKT.IsSolution QuadraticKKT.check at accepted
      simp [validQuadratic] at accepted
    | point p =>
      obtain ⟨result,eq,correct⟩ := endpoint test p accepted
      let side := staircaseSide source
      let coordinate := RationalCircuit.read p 0
      have sideBig : 2 ≤ side := by unfold side staircaseSide; omega
      have width : 0 < p.length := by
        rw [((QuadraticKKT.isSolution_point_iff g p).mp accepted).2.1]
        exact nonempty
      have coordPos : 0 < coordinate.denominator := by
        obtain ⟨ok,_,_,_⟩ := ((QuadraticKKT.isSolution_point_iff g p).mp accepted).2.2.1 0 width
        exact ((Rational.valid_iff coordinate).mp ok).1
      have fPos := insetFraction_den_pos side coordinate (by omega) coordPos
      have decoded := recoverAtRational_correct source (insetFraction side coordinate) fPos
      rw [insetFraction_correct side coordinate sideBig coordPos,eq] at decoded
      change recoverAtRational (source,insetFraction (staircaseSide source) (RationalCircuit.read p 0)) =
        some result at decoded
      simpa only [recoverQuadraticAnswer,test,staircaseBinarySide_eq,decoded,Option.getD_some] using correct

end TFNP.QuadraticKKT.StaircaseSmoothing
