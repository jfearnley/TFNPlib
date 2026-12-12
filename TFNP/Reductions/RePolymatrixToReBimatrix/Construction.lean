import TFNP.Problems.ReBimatrix
import TFNP.Problems.RePolymatrix

/-!
# The payoff construction from restricted polymatrix to restricted bimatrix

There are two actions over each primary index and one action over each
secondary index. The primary-primary block copies the directed
polymatrix payoffs. The other blocks use the cyclic offsets of Section 5.
A shorter side is padded with isolated players, represented by absence
from its list of original player indices.

## References

Batziou, Fearnley, Ghosh and Savani, Section 5 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/abs/2602.18380v2).
-/

namespace TFNP.RePolymatrixToReBimatrix

open Polymatrix
open RestrictedPolymatrixWSNE (GameData)

inductive Move where
  | primary (index : Nat) (one : Bool)
  | secondary (index : Nat)
  deriving Repr, DecidableEq, BEq, PTime.Encoding.BinaryEncoding

def Move.index : Move → Nat
  | .primary i _ | .secondary i => i

def indexCount (n : Nat) : Nat := 2 * n + 2

def moveCount (n : Nat) : Nat := 3 * n + 2

def primaryMoves (n : Nat) : List Move :=
  (List.range n).flatMap fun i => [.primary i false, .primary i true]

def secondaryMoves (n : Nat) : List Move :=
  (List.range (n + 2)).map fun i => .secondary (n + i)

def moves (n : Nat) : List Move :=
  primaryMoves n ++ secondaryMoves n

def shiftIndex (n offset i : Nat) : Nat := (i + offset) % indexCount n

/-- The part of a payoff outside the primary-primary block. The offset is
n+1 for the row player's matrix and n for the transposed column matrix. -/
def secondaryPayoff (n offset : Nat) (own other : Move) : Rational :=
  if other.index == shiftIndex n offset own.index then
    match own, other with
    | .secondary _, .primary .. => ReBimatrix.eight
    | _, _ => Rational.one
  else Rational.zero

def matrixBetween (edges : List Edge₂) (own other : Option Nat) : Matrix₂ :=
  match own, other with
  | some a, some b =>
    match edges.find? (fun e => e.left == a && e.right == b) with
    | some e => e.leftPayoff
    | none => Matrix₂.zero
  | _, _ => Matrix₂.zero

def payoff (n offset : Nat) (owners neighbors : List Nat) (edges : List Edge₂)
    (own other : Move) : Rational :=
  match own, other with
  | .primary i a, .primary j b =>
    (matrixBetween edges owners[i]? neighbors[j]?).entry a b
  | _, _ => secondaryPayoff n offset own other

def payoffMatrix (n offset : Nat) (owners neighbors : List Nat) (edges : List Edge₂) : PayoffMatrix :=
  let actions := moves n
  actions.map fun own => actions.map (payoff n offset owners neighbors edges own)

def side (x : GameData) (color : Bool) : List Nat :=
  (List.range x.game.players.length).filter fun i => colorAt x.colors i == color

def sideSize (x : GameData) : Nat :=
  max (side x false).length (side x true).length

/-- Store each payoff matrix from the owner's perspective. -/
def buildGame (x : GameData) : Game :=
  let left := side x false
  let right := side x true
  let n := max left.length right.length
  let actions := List.replicate (moveCount n) ()
  ⟨[actions, actions],
    [⟨0, 1, payoffMatrix n (n + 1) left right x.game.edges,
      payoffMatrix n n right left x.game.edges⟩]⟩

/-- Use the bound with the action count in place of the index count.
The action count is at least the index count. -/
def bimatrixAccuracy (δ : Rat) (m : Nat) : Rat := δ / (24 * (m : Rat))

def buildData (δ : Rational) (x : GameData) : BimatrixNash.Data :=
  let g := buildGame x
  let tolerance : Rational := ⟨δ.numerator, δ.denominator * (24 * g.actionCount 0)⟩
  ⟨g, tolerance.normalize⟩

/-! ## Indexing and payoff equations -/

@[simp] theorem moves_length (n : Nat) : (moves n).length = moveCount n := by
  have primary (indices : List Nat) :
      (indices.flatMap (fun i => [Move.primary i false, Move.primary i true])).length =
        2 * indices.length := by
    induction indices with
    | nil => rfl
    | cons i is ih =>
      simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
      omega
  simp only [moves, primaryMoves, secondaryMoves, moveCount, primary, List.length_append, List.length_map,
    List.length_range]
  omega

theorem primary_mem_moves {n i : Nat} (hi : i < n) (a : Bool) : Move.primary i a ∈ moves n := by
  apply List.mem_append_left
  apply List.mem_flatMap.mpr
  refine ⟨i, List.mem_range.mpr hi, ?_⟩
  cases a <;> simp

theorem secondary_mem_moves {n i : Nat} (lo : n ≤ i) (hi : i < indexCount n) : Move.secondary i ∈ moves n := by
  apply List.mem_append_right
  apply List.mem_map.mpr
  refine ⟨i - n, List.mem_range.mpr ?_, congrArg Move.secondary (by omega)⟩
  unfold indexCount at hi
  omega

theorem primary_of_mem_moves {n i : Nat} {a : Bool} (h : Move.primary i a ∈ moves n) : i < n := by
  rcases List.mem_append.mp h with hp | hs
  · obtain ⟨j, hj, belongs⟩ := List.mem_flatMap.mp hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, Move.primary.injEq] at belongs
    exact (belongs.elim And.left And.left) ▸ List.mem_range.mp hj
  · obtain ⟨j, _, occurs⟩ := List.mem_map.mp hs
    contradiction

theorem secondary_of_mem_moves {n i : Nat} (h : Move.secondary i ∈ moves n) :
    n ≤ i ∧ i < indexCount n := by
  rcases List.mem_append.mp h with hp | hs
  · obtain ⟨j, _, belongs⟩ := List.mem_flatMap.mp hp
    simp at belongs
  · obtain ⟨j, hj, same⟩ := List.mem_map.mp hs
    have eq := Move.secondary.inj same
    have := List.mem_range.mp hj
    unfold indexCount
    omega

theorem index_of_mem_moves {n : Nat} {a : Move} (h : a ∈ moves n) : a.index < indexCount n := by
  cases a with
  | primary i b =>
    have := primary_of_mem_moves h
    change i < 2 * n + 2
    omega
  | secondary i => exact (secondary_of_mem_moves h).2

theorem shiftIndex_in_range (n offset i : Nat) : shiftIndex n offset i < indexCount n := by
  apply Nat.mod_lt
  unfold indexCount
  omega

theorem shiftIndex_add (n offset other i : Nat) :
    shiftIndex n other (shiftIndex n offset i) = shiftIndex n (offset + other) i := by
  unfold shiftIndex
  rw [Nat.mod_add_mod, Nat.add_assoc]

theorem shiftIndex_inverse (n offset i : Nat) (offsetBound : offset ≤ indexCount n)
    (inside : i < indexCount n) :
    shiftIndex n (indexCount n - offset) (shiftIndex n offset i) = i := by
  rw [shiftIndex_add, Nat.add_sub_of_le offsetBound]
  unfold shiftIndex
  rw [Nat.add_mod_right, Nat.mod_eq_of_lt inside]

/-- Alternating the column player's and row player's cyclic partners
advances by one index. -/
theorem next_index (n i : Nat) :
    shiftIndex n (n + 1) (shiftIndex n (n + 2) i) = shiftIndex n 1 i := by
  rw [shiftIndex_add, show n + 2 + (n + 1) = 1 + indexCount n by unfold indexCount; omega]
  unfold shiftIndex
  rw [← Nat.add_assoc, Nat.add_mod_right]

theorem primary_shifts_to_secondary (n offset i : Nat) (lo : n ≤ offset)
    (hi : offset ≤ n + 2) (primary : i < n) :
    n ≤ shiftIndex n offset i := by
  unfold shiftIndex
  rw [Nat.mod_eq_of_lt (show i + offset < indexCount n by unfold indexCount; omega)]
  omega

theorem payoffMatrix_entry (n offset : Nat) (owners neighbors : List Nat) (edges : List Edge₂)
    (a b : Nat) (ha : a < moveCount n) (hb : b < moveCount n) :
    (payoffMatrix n offset owners neighbors edges).entry a b =
      payoff n offset owners neighbors edges ((moves n)[a]'(by simpa using ha))
        ((moves n)[b]'(by simpa using hb)) := by
  have aBound : a < (moves n).length := by simpa using ha
  have bBound : b < (moves n).length := by simpa using hb
  simp only [PayoffMatrix.entry, payoffMatrix, List.getElem?_map, List.getElem?_eq_getElem aBound,
    List.getElem?_eq_getElem bBound, Option.map_some, Option.getD_some]

theorem buildGame_actionCount (x : GameData) :
    (buildGame x).actionCount 0 = moveCount (sideSize x) ∧
    (buildGame x).actionCount 1 = moveCount (sideSize x) := by
  simp [buildGame, Game.actionCount, sideSize]

private theorem entry_valid_of_matrix (m : Matrix₂) (a b : Bool) (valid : m.valid = true) :
    (m.entry a b).valid = true := by
  cases a <;> cases b <;> simp_all [Matrix₂.entry, Matrix₂.valid, Bool.and_eq_true]

theorem matrixBetween_valid (x : RePolymatrix.Instance) (own other : Option Nat) :
    (matrixBetween x.val.game.edges own other).valid = true := by
  have zero : Matrix₂.zero.valid = true := by simp [Matrix₂.zero, Matrix₂.valid, Rational.zero, Rational.valid_iff]
  cases own <;> cases other <;> simp only [matrixBetween, zero]
  rename_i a b
  cases chosen : x.val.game.edges.find? (fun e => e.left == a && e.right == b) with
  | none => exact zero
  | some e =>
    have member := List.mem_of_find?_eq_some chosen
    have allowed := (x.property.2.1 e member).2.1.1
    have value (a b : Bool) : (e.leftPayoff.entry a b).valid = true := by
      rcases allowed a b with h | h | h <;> rw [h] <;> simp [Rational.zero, Rational.one, RePolymatrix.two, Rational.valid_iff]
    simpa only [Matrix₂.valid, Matrix₂.entry, Bool.and_eq_true, and_assoc] using
      (show (e.leftPayoff.entry false false).valid = true ∧ (e.leftPayoff.entry false true).valid = true ∧
        (e.leftPayoff.entry true false).valid = true ∧ (e.leftPayoff.entry true true).valid = true
        from ⟨value false false, value false true, value true false, value true true⟩)

private theorem payoff_valid (x : RePolymatrix.Instance) (n offset : Nat) (owners neighbors : List Nat)
    (a b : Move) : (payoff n offset owners neighbors x.val.game.edges a b).valid = true := by
  cases a <;> cases b
  · exact entry_valid_of_matrix _ _ _ (matrixBetween_valid _ _ _)
  all_goals
    simp only [payoff, secondaryPayoff]
    split <;> simp [ReBimatrix.eight, Rational.zero, Rational.one, Rational.valid_iff]

theorem payoffMatrix_valid (x : RePolymatrix.Instance) (n offset : Nat) (owners neighbors : List Nat) :
    (payoffMatrix n offset owners neighbors x.val.game.edges).valid (moveCount n) (moveCount n) = true := by
  simp only [PayoffMatrix.valid, payoffMatrix, List.length_map, moves_length, beq_self_eq_true,
    Bool.true_and, List.all_eq_true]
  intro row belongs
  obtain ⟨a, _, rfl⟩ := List.mem_map.mp belongs
  simp only [List.length_map, moves_length, beq_self_eq_true, Bool.true_and, List.all_eq_true]
  intro q belongs
  obtain ⟨b, _, rfl⟩ := List.mem_map.mp belongs
  exact payoff_valid x _ _ _ _ _ _

theorem buildGame_valid (x : RePolymatrix.Instance) : (buildGame x.val).valid = true := by
  have left := payoffMatrix_valid x (sideSize x.val) (sideSize x.val + 1) (side x.val false) (side x.val true)
  have right := payoffMatrix_valid x (sideSize x.val) (sideSize x.val) (side x.val true) (side x.val false)
  have positive : 0 < moveCount (sideSize x.val) := by unfold moveCount; omega
  simp [Game.valid, buildGame, Edge.valid, Game.actionCount, sideSize] at left right ⊢
  exact ⟨positive, left, right⟩

theorem buildData_tolerance (δ : Rational) (x : GameData) :
    (buildData δ x).tolerance.toRat = bimatrixAccuracy δ.toRat (buildData δ x).actionCount := by
  obtain ⟨count0, count1⟩ := buildGame_actionCount x
  have size : (buildData δ x).actionCount = moveCount (sideSize x) := by
    simp only [buildData, BimatrixNash.Data.actionCount, count0, count1, max_self]
  rw [bimatrixAccuracy, size]
  change (⟨δ.numerator, δ.denominator * (24 * (buildGame x).actionCount 0)⟩ : Rational).normalize.toRat = _
  rw [Rational.normalize_toRat, count0]
  norm_num [Rational.toRat_eq_div, div_div]

end TFNP.RePolymatrixToReBimatrix
