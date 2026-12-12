import TFNP.Core.ConstantCertificate
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Correctness
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.CheckedInput
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.ConstructionCertificate
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.RecoveryCertificate

/-! # Restricted Pure-Circuit reduces to graphical-game equilibrium search -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame PTime PTime.Encoding PTime.TM

private def constructionFrame : PairInput Gadgets.binaryEncoding RestrictedPureCircuit.Instance.binaryEncoding :=
  PairInput.ofCanonical constructionInputEncoding (by
    intro g x
    change constructor 0 (Gadgets.binaryEncoding.encode g ++
      (RestrictedPureCircuit.Instance.binaryEncoding.encode x ++ [])) = _
    simp only [constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append])

private def buildGame (input : Gadgets × RestrictedPureCircuit.Instance) : Game :=
  build (checkedInput input)

private noncomputable def buildFixed (g : Gadgets) :
    @Certificate RestrictedPureCircuit.Instance (fun _ => Game)
      RestrictedPureCircuit.Instance.binaryEncoding (fun _ => Game.binaryEncoding) (fun x => buildGame (g, x)) :=
  (constructionFrame.adapt (build_tm_certificate.comp checkedInput_tm_certificate)).comp
    (PairCertificate.pair
      (LinearFixpoint.constantCertificate _ _ g)
      (Certificate.identity RestrictedPureCircuit.Instance.binaryEncoding))

private def withDecoder (d : Decoder) (p : RestrictedPureCircuit.Instance × Profile) : RecoveryInput :=
  ⟨d, p.1, p.2⟩

@[instance_reducible] private def recoveryEncoding (d : Decoder) :
    BinaryEncoding (RestrictedPureCircuit.Instance × Profile) where
  encode p := RecoveryInput.binaryEncoding.encode (withDecoder d p)
  encode_injective x y same := by
    have pair := RecoveryInput.binaryEncoding.encode_injective same
    exact Prod.ext (congrArg RecoveryInput.circuit pair) (congrArg RecoveryInput.profile pair)

private def header (d : Decoder) : Bits := false :: Decoder.binaryEncoding.encode d

private def recoveryFrame (d : Decoder) :
    PairInput RestrictedPureCircuit.Instance.binaryEncoding profileEncoding where
  encoding := recoveryEncoding d
  assemble := (PairBits.scanner true true (header d)).translate
  certified := ⟨(PairBits.scanner true true (header d)).certificate⟩
  agrees x p := by
    rw [PairBits.translate_frame]
    simp only [↓reduceIte, List.append_assoc]
    change header d ++ (RestrictedPureCircuit.Instance.binaryEncoding.encode x ++ profileEncoding.encode p) =
      constructor 0 (Decoder.binaryEncoding.encode d ++
        (RestrictedPureCircuit.Instance.binaryEncoding.encode x ++ (profileEncoding.encode p ++ [])))
    simp only [header, constructor, encodeNat_zero, List.append_nil, List.cons_append, List.nil_append]

private noncomputable def reduction (kind : Equilibrium) (ε : Rational) (g : Gadgets) (d : Decoder)
    (good : g.Valid) (wins : g.WinLose) {admissible : Game → Prop}
    (allows : ∀ game, Game.valid game = true → game.winLose = true → admissible game)
    (correct : ∀ x p, check kind ε (build (g, x)) p = true →
      RestrictedPureCircuit.IsSolution x (recover (withDecoder d (x, p)))) :
    Reduction RestrictedPureCircuit.problem (problemFor kind ε admissible) := by
  let map : RestrictedPureCircuit.Instance → {game : Game // admissible game} := fun x =>
    ⟨buildGame (g, x), allows _ (by
      cases h : x.valid
      · simp [buildGame, checkedInput, h, build, Game.valid]
      · simpa only [buildGame, checkedInput, h, ↓reduceIte] using build_valid good h) (by
      cases h : x.valid
      · simp [buildGame, checkedInput, h, build, Game.winLose]
      · simpa only [buildGame, checkedInput, h, ↓reduceIte] using build_winLose wins x)⟩
  have mapCert : Certified RestrictedPureCircuit.Instance.binaryEncoding (instanceEncodingFor admissible) map :=
    ⟨retypeCertificate (buildFixed g) id map (fun _ => rfl) (fun _ => rfl)⟩
  let recoverMap := fun p : RestrictedPureCircuit.Instance × Profile => recover (withDecoder d p)
  have recCert : Certified (recoveryEncoding d) PureCircuit.Answer.binaryEncoding recoverMap :=
    ⟨retypeCertificate recover_tm_certificate (withDecoder d) recoverMap (fun _ => rfl) (fun _ => rfl)⟩
  refine Reduction.ofCompiled map recoverMap mapCert (recoveryFrame d) recCert (fun x p accepted => ?_)
  cases h : x.valid
  · change RestrictedPureCircuit.IsSolution x (recoverMap (x, p))
    simp [recoverMap, withDecoder, recover, RestrictedPureCircuit.IsSolution, RestrictedPureCircuit.check, h]
  · apply correct x p
    simpa only [problemFor, map, buildGame, checkedInput, h, ↓reduceIte] using accepted

noncomputable def toWellSupported (ε : Rational) (den : 0 < ε.denominator)
    (copies : Nat) (pos : 0 < copies) (enough : ε.toRat + 2 * (1 / 2 : Rat)^copies < 1)
    {admissible : Game → Prop} (allows : ∀ game, game.valid = true → game.winLose = true → admissible game) :
    Reduction RestrictedPureCircuit.problem (problemFor .wellSupported ε admissible) :=
  reduction .wellSupported ε (wsneGadgets copies) (wsneDecoder copies) (wsneGadgets_valid copies pos)
    (wsneGadgets_winLose copies) allows (recover_wsne ε den copies pos enough)

noncomputable def toNash (ε : Rational) (den : 0 < ε.denominator) (width : Nat) (pos : 0 < width)
    (δ : Rat) (marginPos : 0 < δ) (small : δ ≤ 1 / 6) (epsilon : ε.toRat = 1 / 2 - 3 * δ)
    (enough : 2 ≤ (width : Rat) * δ^3)
    {admissible : Game → Prop} (allows : ∀ game, game.valid = true → game.winLose = true → admissible game) :
    Reduction RestrictedPureCircuit.problem (problemFor .nash ε admissible) :=
  reduction .nash ε (nashGadgets width δ) (nashDecoder width δ) (nashGadgets_valid width δ pos)
    (nashGadgets_winLose width δ) allows (recover_nash ε den width pos δ marginPos small epsilon enough)

end TFNP.RestrictedPureCircuitToGraphicalGame
