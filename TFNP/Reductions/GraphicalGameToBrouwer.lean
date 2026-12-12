import TFNP.Core.ConstantCertificate
import TFNP.Reductions.GraphicalGameToBrouwer.MapCertificate
import TFNP.Reductions.GraphicalGameToBrouwer.RecoveryCorrectness

/-! # Well-supported graphical-game equilibrium search reduces to Brouwer -/

namespace TFNP.GraphicalGameToBrouwer

open GraphicalGame RationalCircuit PTime PTime.Encoding PTime.TM

private def mapFrame : PairInput Rational.binaryEncoding Game.binaryEncoding :=
  PairInput.ofCanonical mapInputEncoding (by
    intro ε g
    change constructor 0 (Rational.binaryEncoding.encode ε ++ (Game.binaryEncoding.encode g ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private noncomputable def fixedMap (ε : Rational) :
    @Certificate Game (fun _ => Brouwer.Instance) Game.binaryEncoding
      (fun _ => Brouwer.Instance.binaryEncoding) (fun g => mapProgram (ε, g)) :=
  (mapFrame.adapt mapCertificate).comp
    (PairCertificate.pair (LinearFixpoint.constantCertificate _ _ ε) (Certificate.identity Game.binaryEncoding))

private theorem mapProgram_eq (ε : Rational) (g : Game) (valid : g.valid = true) :
    mapProgram (ε, g) = instanceMap (ε, g) := by
  change finishMap ((ε, g), updateCircuit g, boundedWeights (updateCircuit g)) = _
  rw [boundedWeights_eq _ (updateCircuit_weights g valid)]
  rfl

private def withTolerance (ε : Rational) {admissible : Game → Prop}
    (p : {g : Game // admissible g} × Brouwer.Answer) : RecoveryInput :=
  ⟨ε, p.1.val, p.2⟩

@[instance_reducible] private def recoveryEncoding (ε : Rational) (admissible : Game → Prop) :
    BinaryEncoding ({g : Game // admissible g} × Brouwer.Answer) where
  encode p := RecoveryInput.binaryEncoding.encode (withTolerance ε p)
  encode_injective x y same := by
    have pair := RecoveryInput.binaryEncoding.encode_injective same
    exact Prod.ext (Subtype.ext (congrArg RecoveryInput.game pair)) (congrArg RecoveryInput.answer pair)

private def header (ε : Rational) : Bits := false :: Rational.binaryEncoding.encode ε

private def recoveryFrame (ε : Rational) (admissible : Game → Prop) :
    PairInput (instanceEncodingFor admissible) Brouwer.Answer.binaryEncoding where
  encoding := recoveryEncoding ε admissible
  assemble := (PairBits.scanner true true (header ε)).translate
  certified := ⟨(PairBits.scanner true true (header ε)).certificate⟩
  agrees g answer := by
    rw [PairBits.translate_frame]
    simp only [↓reduceIte, List.append_assoc]
    change header ε ++ (Game.binaryEncoding.encode g.val ++ Brouwer.Answer.binaryEncoding.encode answer) =
      constructor 0 (Rational.binaryEncoding.encode ε ++
        (Game.binaryEncoding.encode g.val ++ (Brouwer.Answer.binaryEncoding.encode answer ++ [])))
    simp only [header, constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]

noncomputable def reduction (ε : Rational) (den : 0 < ε.denominator) (positive : 0 < ε.toRat)
    (admissible : Game → Prop) (valid : ∀ g, admissible g → g.valid = true) :
    Reduction (problemFor .wellSupported ε admissible) Brouwer.problem := by
  let map := fun g : {g : Game // admissible g} => instanceMap (ε, g.val)
  let recoverMap := fun p : {g : Game // admissible g} × Brouwer.Answer => recover (withTolerance ε p)
  have cert : Certified (instanceEncodingFor admissible) Brouwer.Instance.binaryEncoding map :=
    ⟨retypeCertificate (fixedMap ε) Subtype.val map (fun _ => rfl)
      (fun g => congrArg Brouwer.Instance.binaryEncoding.encode (mapProgram_eq ε g.val (valid g.val g.property)).symm)⟩
  have recCert : Certified (recoveryEncoding ε admissible) profileEncoding recoverMap :=
    ⟨retypeCertificate recover_tm_certificate (withTolerance ε) recoverMap (fun _ => rfl) (fun _ => rfl)⟩
  exact Reduction.ofCompiled map recoverMap cert (recoveryFrame ε admissible) recCert
    (fun g answer accepted => recover_correct ε den positive g.val (valid g.val g.property) answer accepted)

end TFNP.GraphicalGameToBrouwer
