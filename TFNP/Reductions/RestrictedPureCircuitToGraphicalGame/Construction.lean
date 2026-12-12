import TFNP.Problems.RestrictedPureCircuit
import TFNP.Data.GraphicalGame.Basic

/-!
# Graphical-game gadgets at a fixed replication width

Each circuit variable has a block of primary players and, when used,
a block of copying players. A primary player's payoff depends only on
the gate that produces its variable. The payoff tables and replication
widths come from the fixed approximation guarantee.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §§3 and 4 of
[Tight Inapproximability for Graphical Games](https://arxiv.org/abs/2209.15151v1).
-/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open PTime.Encoding GraphicalGame PureCircuit

structure Gadgets where
  primary : List Unit
  copies : List Unit
  negation : PayoffTable
  conjunction : PayoffTable
  purifyLow : PayoffTable
  purifyHigh : PayoffTable
  deriving BinaryEncoding

def Gadgets.stride (g : Gadgets) : Nat :=
  g.primary.length + g.copies.length

def Gadgets.slot (g : Gadgets) (node replica : Nat) : Nat :=
  node * g.stride + replica

def Gadgets.inputs (g : Gadgets) (node : Nat) : List Nat :=
  (List.range g.primary.length).map (g.slot node)

def Gadgets.purifyInputs (g : Gadgets) (node : Nat) : List Nat :=
  if g.copies.isEmpty then g.inputs node
  else (List.range' g.primary.length g.copies.length).map (g.slot node)

def copyingTable : PayoffTable :=
  .branch (.leaf Rational.one Rational.zero) (.leaf Rational.zero Rational.one)

def defaultPlayer : Player := ⟨[], .leaf Rational.one Rational.one⟩

def gatePlayer (g : Gadgets) (node : Nat) : PureCircuit.Gate → Player
  | .not input _ => ⟨g.inputs input, g.negation⟩
  | .and left right _ => ⟨g.inputs left ++ g.inputs right, g.conjunction⟩
  | .purify input left _ =>
    ⟨g.purifyInputs input, if node == left then g.purifyLow else g.purifyHigh⟩
  | .nor .. => defaultPlayer

def buildPlayer (g : Gadgets) (gates : List PureCircuit.Gate) (index : Nat) : Player :=
  let node := index / g.stride
  let replica := index % g.stride
  if replica < g.primary.length then
    match gates.find? (fun gate => gate.outputs.contains node) with
    | some gate => gatePlayer g node gate
    | none => defaultPlayer
  else ⟨[g.slot node 0], copyingTable⟩

def build (input : Gadgets × RestrictedPureCircuit.Instance) : Game :=
  let (g, x) := input
  ⟨(List.range (x.circuit.nodes.length * g.stride)).map (buildPlayer g x.circuit.gates)⟩

end TFNP.RestrictedPureCircuitToGraphicalGame
