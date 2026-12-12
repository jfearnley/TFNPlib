import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Construction

/-! # Decode each replicated circuit variable from a mixed profile -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open PTime.Encoding GraphicalGame PureCircuit

structure Decoder where
  primary : List Unit
  copies : List Unit
  low : Rational
  high : Rational
  deriving BinaryEncoding

def decode (decoder : Decoder) (p : Profile) (node : Nat) : Value :=
  let start := node * (decoder.primary.length + decoder.copies.length)
  let players := (List.range decoder.primary.length).map (start + ·)
  if players.all (fun i => (probabilityAt p i).le decoder.low) then .zero
  else if players.all (fun i => decoder.high.le (probabilityAt p i)) then .one
  else .indeterminate

structure RecoveryInput where
  decoder : Decoder
  circuit : RestrictedPureCircuit.Instance
  profile : Profile
  deriving BinaryEncoding

def recover (input : RecoveryInput) : PureCircuit.Answer :=
  if input.circuit.valid then
    .assignment ((List.range input.circuit.circuit.nodes.length).map (decode input.decoder input.profile))
  else .invalidInstance

end TFNP.RestrictedPureCircuitToGraphicalGame
