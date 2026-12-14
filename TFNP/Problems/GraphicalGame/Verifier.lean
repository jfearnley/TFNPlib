import TFNP.Problems.GraphicalGame.Semantics
import TFNP.Data.GraphicalGame.CircuitSemantics
import TFNP.Data.GraphicalGame.ScoreCertificate
import TFNP.Data.Circuit.RationalTrace.WeightedEvaluation
import PTime.TM.Pair

/-! # PTime verifiers for the two graphical-game equilibrium notions -/

namespace TFNP.GraphicalGame

open PTime PTime.Encoding PTime.TM RationalCircuit LinearFixpoint

structure VerificationInput where
  kind : Equilibrium
  tolerance : Rational
  game : Game
  profile : Profile
  deriving BinaryEncoding

def evaluationInput (input : VerificationInput) : WeightedEvaluationInput :=
  (scoreCircuit input.game, input.profile)

def checkScores (input : VerificationInput × List Rational) : Bool :=
  let (request, trace) := input
  let pins := (bank request.game.players.length request.game.players).pins
  mixed request.game request.profile &&
    request.profile.all (fun q => q.encodedLength ≤ answerCap request.tolerance request.game) &&
    ((0 < request.tolerance.denominator) &&
      (List.range request.game.players.length).all (fun i =>
        let pair := pins[i]?.getD (0, 0)
        checkPayoffs request.kind request.tolerance (probabilityAt request.profile i)
          (read trace pair.1) (read trace pair.2)))

def verify (input : VerificationInput) : Bool :=
  checkScores (input, evaluateWeighted (evaluationInput input))

ptime_encoding verificationWithTraceEncoding : VerificationInput × List Rational

set_option maxRecDepth 10000 in
ptime_compile_compact evaluationInput

set_option maxRecDepth 10000 in
ptime_compile_compact checkScores

private theorem evaluationLayout (input : VerificationInput) (trace : List Rational) :
    verificationWithTraceEncoding.encode (input, trace) = constructor 0
      (VerificationInput.binaryEncoding.encode input ++ (linearTraceOutputEncoding.encode trace ++ [])) := by
  rcases input with ⟨kind, tolerance, game, profile⟩
  rfl

noncomputable def verifyCertificate :
    @Certificate VerificationInput (fun _ => Bool) VerificationInput.binaryEncoding
      (fun _ => boolBinaryEncoding) verify := by
  let evaluated : @Certificate VerificationInput (fun _ => List Rational) VerificationInput.binaryEncoding
      (fun _ => linearTraceOutputEncoding) (evaluateWeighted ∘ evaluationInput) :=
    evaluateWeightedCertificate.comp evaluationInput_tm_certificate
  let pair : @Certificate VerificationInput (fun _ => VerificationInput × List Rational)
      VerificationInput.binaryEncoding (fun _ => verificationWithTraceEncoding)
      (fun input => (input, evaluateWeighted (evaluationInput input))) :=
    (Certificate.identity VerificationInput.binaryEncoding).pairConstructor evaluated evaluationLayout
  exact checkScores_tm_certificate.comp pair

theorem verify_iff (input : VerificationInput) (valid : input.game.valid = true) :
    verify input = true ↔ check input.kind input.tolerance input.game input.profile = true := by
  let g := input.game
  let p := input.profile
  let ε := input.tolerance
  by_cases profile : mixed g p = true
  · by_cases positive : 0 < ε.denominator
    · have evaluated : evaluateWeighted (evaluationInput input) = (scoreCircuit g).evaluate p := by
        apply evaluateWeighted_eq (scoreCircuit g) p (evaluateWeights [] (scoreCircuit g).gates)
        · exact scoreCircuit_weights g valid
        · simpa only [scoreCircuit, List.length_map] using mixed_width profile
        · exact mixed_valid profile
      have tolerance : 0 < input.tolerance.denominator := positive
      rw [check_iff tolerance valid]
      simp only [verify, evaluated, checkScores, Bool.and_eq_true, List.all_eq_true, List.mem_range,
        decide_eq_true tolerance, true_and]
      refine and_congr_right fun _ => ?_
      constructor
      · intro accepted i hi
        let pair := ((bank g.players.length g.players).pins[i]?).getD (0, 0)
        have values := scoreCircuit_values g p valid profile i hi
        have verified := accepted i hi
        have hz := (Rational.valid_iff _ |>.mp ((scoreCircuit g).evaluated_read_valid p pair.1)).1
        have ho := (Rational.valid_iff _ |>.mp ((scoreCircuit g).evaluated_read_valid p pair.2)).1
        have hp := (probabilityAt_unit (Bool.and_eq_true_iff.mp profile).2 i).1
        change checkPayoffs input.kind ε (probabilityAt p i)
          (read ((scoreCircuit g).evaluate p) pair.1) (read ((scoreCircuit g).evaluate p) pair.2) = true at verified
        have equilibrium := (checkPayoffs_iff input.kind positive hp hz ho).mp verified
        change (read ((scoreCircuit g).evaluate p) pair.1).toRat = _ ∧
          (read ((scoreCircuit g).evaluate p) pair.2).toRat = _ at values
        rwa [values.1, values.2] at equilibrium
      · intro accepted i hi
        let pair := ((bank g.players.length g.players).pins[i]?).getD (0, 0)
        have values := scoreCircuit_values g p valid profile i hi
        have hz := (Rational.valid_iff _ |>.mp ((scoreCircuit g).evaluated_read_valid p pair.1)).1
        have ho := (Rational.valid_iff _ |>.mp ((scoreCircuit g).evaluated_read_valid p pair.2)).1
        have hp := (probabilityAt_unit (Bool.and_eq_true_iff.mp profile).2 i).1
        change checkPayoffs input.kind ε (probabilityAt p i)
          (read ((scoreCircuit g).evaluate p) pair.1) (read ((scoreCircuit g).evaluate p) pair.2) = true
        rw [checkPayoffs_iff input.kind positive hp hz ho, values.1, values.2]
        exact accepted i hi
    · simp [verify, checkScores, check, ε, positive]
  · have failed : mixed g p = false := Bool.eq_false_iff.mpr profile
    simp [verify, checkScores, check, g, p, failed]

private def request (kind : Equilibrium) (ε : Rational) {admissible : Game → Prop}
    (input : {g : Game // admissible g} × Profile) : VerificationInput :=
  ⟨kind, ε, input.1.val, input.2⟩

@[instance_reducible] private def inputEncoding (kind : Equilibrium) (ε : Rational)
    (admissible : Game → Prop) : BinaryEncoding ({g : Game // admissible g} × Profile) where
  encode input := VerificationInput.binaryEncoding.encode (request kind ε input)
  encode_injective x y same := by
    have equal := VerificationInput.binaryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg VerificationInput.game equal))
      (congrArg VerificationInput.profile equal)

private def header (kind : Equilibrium) (ε : Rational) : Bits :=
  false :: (Equilibrium.binaryEncoding.encode kind ++ Rational.binaryEncoding.encode ε)

private theorem input_layout (kind : Equilibrium) (ε : Rational) {admissible : Game → Prop}
    (g : {g : Game // admissible g}) (p : Profile) :
    (inputEncoding kind ε admissible).encode (g, p) =
      header kind ε ++ ((instanceEncodingFor admissible).encode g ++ profileEncoding.encode p) := by
  change constructor 0 (Equilibrium.binaryEncoding.encode kind ++
    (Rational.binaryEncoding.encode ε ++ (Game.binaryEncoding.encode g.val ++
      (profileEncoding.encode p ++ [])))) = _
  simp only [header, constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append,
    List.append_assoc]
  rfl

private def inputAdapter (kind : Equilibrium) (ε : Rational) (admissible : Game → Prop) :
    PairInput (instanceEncodingFor admissible) profileEncoding where
  encoding := inputEncoding kind ε admissible
  assemble := (PairBits.scanner true true (header kind ε)).translate
  certified := ⟨(PairBits.scanner true true (header kind ε)).certificate⟩
  agrees g p := by
    rw [PairBits.translate_frame, input_layout]
    simp only [↓reduceIte, List.append_assoc]

noncomputable def verifierFor (kind : Equilibrium) (ε : Rational) (admissible : Game → Prop)
    (valid : ∀ g, admissible g → g.valid = true) : Verifier (problemFor kind ε admissible) where
  check input := verify (request kind ε input)
  input := inputAdapter kind ε admissible
  certified := ⟨retypeCertificate (c := inputEncoding kind ε admissible) verifyCertificate
    (request kind ε) (fun p => verify (request kind ε p)) (fun _ => rfl) (fun _ => rfl)⟩
  correct g p := verify_iff (request kind ε (g, p)) (by
    change g.val.valid = true
    exact valid g.val g.property)

end TFNP.GraphicalGame

namespace TFNP

noncomputable def graphicalGameNash (ε : Rational) : FNPProblem :=
  ⟨GraphicalGame.nashProblem ε, ⟨GraphicalGame.verifierFor .nash ε GraphicalGame.WellFormed (fun _ h => h)⟩⟩

noncomputable def graphicalGameWSNE (ε : Rational) : FNPProblem :=
  ⟨GraphicalGame.wellSupportedProblem ε,
    ⟨GraphicalGame.verifierFor .wellSupported ε GraphicalGame.WellFormed (fun _ h => h)⟩⟩

end TFNP

namespace TFNP

noncomputable def winLoseGraphicalGameNash (ε : Rational) : FNPProblem :=
  ⟨GraphicalGame.problemFor .nash ε GraphicalGame.WinLose,
    ⟨GraphicalGame.verifierFor .nash ε GraphicalGame.WinLose (fun _ h => h.1)⟩⟩

noncomputable def winLoseGraphicalGameWSNE (ε : Rational) : FNPProblem :=
  ⟨GraphicalGame.problemFor .wellSupported ε GraphicalGame.WinLose,
    ⟨GraphicalGame.verifierFor .wellSupported ε GraphicalGame.WinLose (fun _ h => h.1)⟩⟩

end TFNP
