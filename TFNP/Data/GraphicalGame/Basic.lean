import TFNP.Data.Polymatrix.Probability
import TFNP.Data.RationalSize
import TFNP.Data.ListEncodingSize

/-!
# Two-action graphical games

Each local payoff table is stored as a full binary tree. A branch selects
the next neighbor's action and a leaf contains the payoffs for the
player's two actions. A mixed strategy is represented by its probability
of action one.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §2.1 of
[Tight Inapproximability for Graphical Games](https://arxiv.org/abs/2209.15151v1).
-/

namespace TFNP.GraphicalGame

open PTime.Encoding

inductive PayoffTable where
  | leaf (zero one : Rational)
  | branch (zero one : PayoffTable)
  deriving Repr, BinaryEncoding

structure Player where
  neighbors : List Nat
  table : PayoffTable
  deriving Repr, BinaryEncoding

structure Game where
  players : List Player
  deriving Repr, BinaryEncoding

abbrev Profile := List Rational

ptime_encoding playerListEncoding : List Player
ptime_encoding profileEncoding : Profile

def PayoffTable.valid : PayoffTable → Nat → Bool
  | .leaf zero one, 0 =>
    Polymatrix.Rational.probability zero && Polymatrix.Rational.probability one
  | .branch zero one, depth + 1 => zero.valid depth && one.valid depth
  | _, _ => false

def Player.valid (count index : Nat) (p : Player) : Bool :=
  p.neighbors.all (fun j => j < count && j != index) &&
  p.neighbors.dedup.length == p.neighbors.length &&
  p.table.valid p.neighbors.length

def Game.valid (g : Game) : Bool :=
  (g.players.zipIdx 0).all (fun (p, i) => p.valid g.players.length i)

def probabilityAt (p : Profile) (i : Nat) : Rational :=
  Polymatrix.probabilityAt p i

def mixed (g : Game) (p : Profile) : Bool :=
  p.length == g.players.length && p.all Polymatrix.Rational.probability

def mix (p a b : Rational) : Rational :=
  ((Rational.one.subRaw p).mulRaw a).addRaw (p.mulRaw b)

def PayoffTable.score : PayoffTable → List Rational → Bool → Rational
  | .leaf zero one, _, action => if action then one else zero
  | .branch zero one, p :: ps, action => mix p (zero.score ps action) (one.score ps action)
  | .branch .., [], _ => Rational.zero

def Player.score (player : Player) (p : Profile) (action : Bool) : Rational :=
  player.table.score (player.neighbors.map (probabilityAt p)) action

def PayoffTable.value : PayoffTable → List Rat → Bool → Rat
  | .leaf zero one, _, action => if action then one.toRat else zero.toRat
  | .branch zero one, p :: ps, action =>
    (1 - p) * zero.value ps action + p * one.value ps action
  | .branch .., [], _ => 0

def Player.value (player : Player) (p : Nat → Rat) (action : Bool) : Rat :=
  player.table.value (player.neighbors.map p) action

def PayoffTable.winLose : PayoffTable → Bool
  | .leaf zero one => binary zero && binary one
  | .branch zero one => zero.winLose && one.winLose
where
  binary q := q.denominator == 1 && (q.numerator == 0 || q.numerator == 1)

def Game.winLose (g : Game) : Bool :=
  g.players.all (fun p => p.table.winLose)

theorem Game.players_le_encoding (g : Game) :
    g.players.length ≤ (Game.binaryEncoding.encode g).length := by
  have bound (ps : List Player) : ps.length ≤ (playerListEncoding.encode ps).length := by
    induction ps with
    | nil => simp
    | cons p ps ih =>
      change ps.length + 1 ≤
        (constructor 1 (Player.binaryEncoding.encode p ++ (playerListEncoding.encode ps ++ []))).length
      simp only [constructor, encodeNat_one, List.length_append, List.length_cons, List.length_nil]
      omega
  rcases g with ⟨ps⟩
  change ps.length ≤ (constructor 0 (playerListEncoding.encode ps ++ [])).length
  simp only [constructor, List.append_nil, List.length_append]
  exact (bound ps).trans (Nat.le_add_left ..)

def profileSize (p : Profile) : Nat :=
  listEncodingSize Rational.encodedLength p

theorem profileSize_eq (p : Profile) : profileSize p = (profileEncoding.encode p).length := by
  apply listEncodingSize_eq Rational.encodedLength Rational.binaryEncoding.encode profileEncoding.encode
  · exact Rational.encodedLength_eq
  · rfl
  · intro q qs
    change constructor 1 (Rational.binaryEncoding.encode q ++ (profileEncoding.encode qs ++ [])) = _
    simp only [List.append_nil]

end TFNP.GraphicalGame
