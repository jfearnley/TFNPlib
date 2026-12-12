import TFNP.Reductions.BimatrixNashToBimatrix

/-! # Adapting game-map and profile-recovery certificates to bimatrix subtypes -/

namespace TFNP.BimatrixCertificates

open PTime.Encoding PTime.TM Polymatrix

private theorem readGame_certified (admissible : BimatrixNash.Data → Prop) :
    Certified (BimatrixNash.instanceEncoding admissible) Game.binaryEncoding (fun x => x.val.game) :=
  ⟨retypeCertificate BimatrixNashToBimatrix.gameData_tm_certificate Subtype.val _
    (fun _ => rfl) (fun _ => rfl)⟩

theorem mapCertified {source target : BimatrixNash.Data → Prop}
    {gameMap : Game → Game} {addTolerance : Game → BimatrixNash.Data}
    {map : {x // source x} → {x // target x}}
    (gameCert : Certified Game.binaryEncoding Game.binaryEncoding gameMap)
    (dataCert : Certified Game.binaryEncoding BimatrixNash.Data.binaryEncoding addTolerance)
    (agrees : ∀ x, (map x).val = addTolerance (gameMap x.val.game)) :
    Certified (BimatrixNash.instanceEncoding source) (BimatrixNash.instanceEncoding target) map := by
  obtain ⟨readGame⟩ := readGame_certified source
  obtain ⟨game⟩ := gameCert
  obtain ⟨data⟩ := dataCert
  exact ⟨retypeCertificate (c := BimatrixNash.instanceEncoding source)
    (d := BimatrixNash.instanceEncoding target) ((data.comp game).comp readGame) id map
    (fun _ => rfl) (fun x => congrArg BimatrixNash.Data.binaryEncoding.encode (agrees x))⟩

theorem recoverCertified {source : BimatrixNash.Data → Prop}
    {raw : Game × Profile → Profile} {recover : {x // source x} × Profile → Profile}
    (rawCert : Certified (pairEncoding Game.binaryEncoding probabilityProfileEncoding)
      probabilityProfileEncoding raw)
    (agrees : ∀ x, recover x = raw (x.1.val.game, x.2)) :
    Certified (pairEncoding (BimatrixNash.instanceEncoding source) probabilityProfileEncoding)
      probabilityProfileEncoding recover := by
  obtain ⟨readGame⟩ := readGame_certified source
  obtain ⟨machine⟩ := rawCert
  let input := BimatrixNash.instanceEncoding source
  let profile := probabilityProfileEncoding
  let prepared := PairCertificate.pair (readGame.comp (PairCertificate.first input profile))
    (PairCertificate.second input profile)
  exact ⟨retypeCertificate (machine.comp prepared) id recover (fun _ => rfl)
    (fun x => congrArg profile.encode (agrees x))⟩

end TFNP.BimatrixCertificates
