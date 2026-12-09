import TFNP.Data.Rational

/-!
# Finite rational polymatrix games

Each player has an explicit nonempty action list. An interaction stores
the two payoff matrices from their owners' perspectives. The row index is
the owner's action and the column index is the neighbor's action. Total
payoffs sum the contributions from all incident interactions.
-/

namespace TFNP.Polymatrix

open PTime.Encoding

abbrev PayoffMatrix := List (List Rational)

structure Edge where
  left : Nat
  right : Nat
  leftPayoff : PayoffMatrix
  rightPayoff : PayoffMatrix
  deriving Repr, DecidableEq, BinaryEncoding

structure Game where
  actions : List (List Unit)
  edges : List Edge
  deriving Repr, DecidableEq, BinaryEncoding

def Game.actionCount (g : Game) (i : Nat) : Nat := (g.actions[i]?.getD []).length

def PayoffMatrix.entry (m : PayoffMatrix) (own neighbor : Nat) : Rational :=
  ((m[own]?.getD [])[neighbor]?).getD Rational.zero

def PayoffMatrix.valid (m : PayoffMatrix) (own neighbor : Nat) : Bool :=
  m.length == own && m.all (fun row => row.length == neighbor && row.all Rational.valid)

def Edge.valid (e : Edge) (g : Game) : Bool :=
  e.left < g.actions.length && e.right < g.actions.length && e.left != e.right &&
    e.leftPayoff.valid (g.actionCount e.left) (g.actionCount e.right) &&
    e.rightPayoff.valid (g.actionCount e.right) (g.actionCount e.left)

def Game.valid (g : Game) : Bool :=
  g.actions.all (fun actions => 0 < actions.length) && g.edges.all (fun e => e.valid g)

def Game.Legal (g : Game) (actions : Nat → Nat) : Prop :=
  ∀ i < g.actions.length, actions i < g.actionCount i

def Edge.purePayoff (e : Edge) (actions : Nat → Nat) (i : Nat) : Rat :=
  if i == e.left then (e.leftPayoff.entry (actions i) (actions e.right)).toRat
  else if i == e.right then (e.rightPayoff.entry (actions i) (actions e.left)).toRat
  else 0

def Game.purePayoff (g : Game) (actions : Nat → Nat) (i : Nat) : Rat :=
  (g.edges.map fun e => e.purePayoff actions i).sum

/-- Total pure payoffs lie in the unit interval. A nonconstant payoff
attains both endpoints, and a constant payoff equals zero. -/
def Game.Normalized (g : Game) : Prop :=
  ∀ i < g.actions.length,
    (∀ a, g.Legal a → 0 ≤ g.purePayoff a i ∧ g.purePayoff a i ≤ 1) ∧
    (∃ a, g.Legal a ∧ g.purePayoff a i = 0) ∧
    ((∃ a, g.Legal a ∧ g.purePayoff a i = 1) ∨ ∀ a, g.Legal a → g.purePayoff a i = 0)

def PayoffMatrix.expected (m : PayoffMatrix) (own neighbors : Nat) (p : Nat → Rat) : Rat :=
  ((List.range neighbors).map fun b => p b * (m.entry own b).toRat).sum

def Edge.actionPayoff (e : Edge) (g : Game) (p : Nat → Nat → Rat) (i a : Nat) : Rat :=
  if i == e.left then e.leftPayoff.expected a (g.actionCount e.right) (p e.right)
  else if i == e.right then e.rightPayoff.expected a (g.actionCount e.left) (p e.left)
  else 0

def Game.actionPayoff (g : Game) (p : Nat → Nat → Rat) (i a : Nat) : Rat :=
  (g.edges.map fun e => e.actionPayoff g p i a).sum

def Game.MixedProfile (g : Game) (p : Nat → Nat → Rat) : Prop :=
  ∀ i < g.actions.length,
    (∀ a < g.actionCount i, 0 ≤ p i a) ∧ ((List.range (g.actionCount i)).map (p i)).sum = 1

/-- Every action in support has payoff within the additive tolerance of
every other action of the same player. -/
def Game.WellSupported (g : Game) (ε : Rat) (p : Nat → Nat → Rat) : Prop :=
  ∀ i < g.actions.length, ∀ a < g.actionCount i, ∀ b < g.actionCount i,
    0 < p i a → g.actionPayoff p i b - g.actionPayoff p i a ≤ ε

end TFNP.Polymatrix
