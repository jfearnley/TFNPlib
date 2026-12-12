import TFNP.Problems.PathPolymatrixNash

/-!
# The caterpillar and path game representations

A group contains a spine player and the following leaf. A link from group
`i` to group `i+1` contains the game between their spine players and the
game between group `i`'s leaf and group `i+1`'s spine player. The first
spine player and last leaf can be made dummy players by zero payoffs.

Joining the groups gives one path player per group and 400 actions per
player. The ordered pair `(a,b)` is encoded as `20 * a + b`.

## Reference

Deligkas, Fearnley and Savani, Lemma 16 of
[Path Polymatrix Games are PPAD-hard](https://arxiv.org/html/2002.12119v2#S6).
-/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar

open PTime.Encoding Polymatrix

structure Interaction where
  left : PayoffMatrix
  right : PayoffMatrix
  deriving Repr, Inhabited, BinaryEncoding

structure Link where
  spine : Interaction
  branch : Interaction
  deriving Repr, Inhabited, BinaryEncoding

abbrev Data := List Link

def addPayoffs (a b : Rational) : Rational := a.normalize.add b.normalize

theorem addPayoffs_valid (a b : Rational) : (addPayoffs a b).valid = true :=
  Rational.normalize_valid _

theorem addPayoffs_toRat (a b : Rational) : (addPayoffs a b).toRat = a.toRat + b.toRat := by
  have positive (q : Rational) : q.normalize.denominator ≠ 0 :=
    ((Rational.valid_iff _).mp (Rational.normalize_valid q)).1.ne'
  rw [addPayoffs, Rational.add_toRat _ _ (positive a) (positive b), Rational.normalize_toRat,
    Rational.normalize_toRat]

def matrix (rows columns : Nat) (payoff : Nat → Nat → Rational) : PayoffMatrix :=
  (List.range rows).map fun i => (List.range columns).map (payoff i)

theorem matrix_valid (rows columns : Nat) (payoff : Nat → Nat → Rational)
    (valid : ∀ i j, (payoff i j).valid = true) : (matrix rows columns payoff).valid rows columns = true := by
  simp only [matrix, PayoffMatrix.valid, List.length_map, List.length_range, beq_self_eq_true,
    Bool.true_and, List.all_eq_true, List.mem_map, List.mem_range]
  rintro row ⟨i, _, rfl⟩
  simp only [List.length_map, List.length_range, beq_self_eq_true, Bool.true_and,
    List.all_eq_true, List.mem_map, List.mem_range]
  rintro _ ⟨j, _, rfl⟩
  exact valid i j

def joinedLeft (link : Link) (a b : Nat) : Rational :=
  addPayoffs (link.spine.left.entry (a / 20) (b / 20))
    (link.branch.left.entry (a % 20) (b / 20))

def joinedRight (link : Link) (b a : Nat) : Rational :=
  addPayoffs (link.spine.right.entry (b / 20) (a / 20))
    (link.branch.right.entry (b / 20) (a % 20))

def joinEdge (input : Link × Nat) : Edge :=
  let (link, i) := input
  ⟨i, i + 1, matrix 400 400 (joinedLeft link), matrix 400 400 (joinedRight link)⟩

def join (links : Data) : Game :=
  let moves := List.replicate 400 ()
  let actions := moves :: links.map (fun _ => moves)
  let edges := (List.range links.length).map fun i => joinEdge (links[i]?.getD default, i)
  ⟨actions, edges⟩

@[simp] theorem join_playerCount (links : Data) : (join links).actions.length = links.length + 1 := by
  simp only [join, List.length_cons, List.length_map]

theorem join_actionCount (links : Data) (i : Nat) (hi : i < (join links).actions.length) :
    (join links).actionCount i = 400 := by
  have rows : (join links).actions = List.replicate (links.length + 1) (List.replicate 400 ()) := by
    change List.replicate 400 () :: links.map (fun _ => List.replicate 400 ()) = _
    rw [List.map_const']
    exact List.replicate_succ.symm
  have inside : i < links.length + 1 := (join_playerCount links) ▸ hi
  simp only [Game.actionCount, rows, List.getElem?_replicate_of_lt inside, Option.getD_some,
    List.length_replicate]

theorem join_wellFormed (links : Data) : PathPolymatrixNash.WellFormed 400 (join links) := by
  have positive : 0 < (join links).actions.length := by simp
  have actionBounds : ∀ row ∈ (join links).actions, row.length = 400 := by
    intro row member
    simp only [join, List.mem_cons, List.mem_map] at member
    rcases member with rfl | ⟨_, _, rfl⟩ <;> exact List.length_replicate
  refine ⟨?_, positive, fun row hr => (actionBounds row hr).le, ?_⟩
  · simp only [Game.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
    refine ⟨fun row hr => by rw [actionBounds row hr]; decide, ?_⟩
    intro edge member
    simp only [join, List.mem_map, List.mem_range] at member
    obtain ⟨i, hi, rfl⟩ := member
    have leftIn : i < (join links).actions.length := by simp; omega
    have rightIn : i + 1 < (join links).actions.length := by simp; omega
    simp only [Edge.valid, joinEdge, leftIn, rightIn, decide_true, Bool.true_and,
      join_actionCount links i leftIn, join_actionCount links (i+1) rightIn]
    have leftPay := matrix_valid 400 400 (joinedLeft (links[i]?.getD default))
      (fun _ _ => addPayoffs_valid _ _)
    have rightPay := matrix_valid 400 400 (joinedRight (links[i]?.getD default))
      (fun _ _ => addPayoffs_valid _ _)
    simp [leftPay, rightPay]
  · simp only [join, List.map_map, Function.comp_def, joinEdge, List.length_cons,
      List.length_map, Nat.add_sub_cancel]

def joinInstance (links : Data) : PathPolymatrixNash.Instance 400 :=
  ⟨join links, join_wellFormed links⟩

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar
