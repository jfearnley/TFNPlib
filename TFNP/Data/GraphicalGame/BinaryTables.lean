import TFNP.Data.GraphicalGame.Basic
import TFNP.Data.BernoulliCount

/-!
# Win-lose payoff tables from counts of action-one choices

These tables are constructed once for a fixed gadget width. The proofs
identify action-one scores with finite Bernoulli event probabilities.
-/

namespace TFNP.GraphicalGame

open BernoulliCount

def indicator (b : Bool) : Rat := if b then 1 else 0

def outcome (b : Bool) : PayoffTable :=
  if b then .leaf Rational.zero Rational.one else .leaf Rational.one Rational.zero

def countTable (event : Nat → Bool) : Nat → Nat → PayoffTable
  | 0, count => outcome (event count)
  | depth + 1, count =>
    .branch (countTable event depth count) (countTable event depth (count + 1))

def conjunctionTable (left right : Nat → Bool) (rightDepth : Nat) : Nat → Nat → PayoffTable
  | 0, count => countTable (fun n => left count && right n) rightDepth 0
  | depth + 1, count =>
    .branch (conjunctionTable left right rightDepth depth count)
      (conjunctionTable left right rightDepth depth (count + 1))

theorem countTable_valid (event : Nat → Bool) (depth count : Nat) :
    (countTable event depth count).valid depth = true := by
  induction depth generalizing count with
  | zero =>
    change (outcome (event count)).valid 0 = true
    cases event count <;>
      simp [outcome, PayoffTable.valid, Polymatrix.Rational.probability, Rational.valid,
        Rational.gcd_eq, Rational.one, Rational.zero]
  | succ depth ih => simp only [countTable, PayoffTable.valid, ih, Bool.and_self]

theorem conjunctionTable_valid (left right : Nat → Bool) (rightDepth depth count : Nat) :
    (conjunctionTable left right rightDepth depth count).valid (depth + rightDepth) = true := by
  induction depth generalizing count with
  | zero => simpa only [conjunctionTable, Nat.zero_add] using
      countTable_valid (fun n => left count && right n) rightDepth 0
  | succ depth ih =>
    simp only [Nat.succ_add, conjunctionTable, PayoffTable.valid, ih, Bool.and_self]

theorem countTable_winLose (event : Nat → Bool) (depth count : Nat) :
    (countTable event depth count).winLose = true := by
  induction depth generalizing count with
  | zero =>
    change (outcome (event count)).winLose = true
    cases event count <;> decide
  | succ depth ih => simp only [countTable, PayoffTable.winLose, ih, Bool.and_self]

theorem conjunctionTable_winLose (left right : Nat → Bool) (rightDepth depth count : Nat) :
    (conjunctionTable left right rightDepth depth count).winLose = true := by
  induction depth generalizing count with
  | zero => exact countTable_winLose (fun n => left count && right n) rightDepth 0
  | succ depth ih => simp only [conjunctionTable, PayoffTable.winLose, ih, Bool.and_self]

@[simp] theorem outcome_value (b : Bool) (action : Bool) :
    (outcome b).value [] action = indicator (b == action) := by
  cases b <;> cases action <;> rfl

theorem countTable_value (event : Nat → Bool) (ps : List Rat) (count : Nat) (action : Bool) :
    (countTable event ps.length count).value ps action =
      expect ps (fun k => indicator (event (count + k) == action)) := by
  induction ps generalizing count with
  | nil => simp only [List.length_nil, countTable, outcome_value, expect, Nat.add_zero]
  | cons p ps ih =>
    simp only [List.length_cons, countTable, PayoffTable.value, ih, expect]
    congr 2
    apply expect_congr
    intro k _
    rw [Nat.add_right_comm count 1 k, Nat.add_assoc]

theorem conjunctionTable_value_one (left right : Nat → Bool) (ps qs : List Rat) (count : Nat) :
    (conjunctionTable left right qs.length ps.length count).value (ps ++ qs) true =
      expect ps (fun k => indicator (left (count + k))) * expect qs (fun k => indicator (right k)) := by
  induction ps generalizing count with
  | nil =>
    simp only [List.length_nil, conjunctionTable, List.nil_append, countTable_value, expect, Nat.add_zero,
      Nat.zero_add, beq_true]
    cases left count <;> simp [indicator]
  | cons p ps ih =>
    simp only [List.length_cons, conjunctionTable, List.cons_append, PayoffTable.value, expect, ih]
    have shift : (fun k => indicator (left (count + 1 + k))) =
        (fun k => indicator (left (count + (k + 1)))) := by
      funext k
      rw [Nat.add_right_comm count 1 k, Nat.add_assoc]
    rw [shift]
    ring

theorem countTable_complement (event : Nat → Bool) (ps : List Rat) (count : Nat) :
    (countTable event ps.length count).value ps false =
      1 - (countTable event ps.length count).value ps true := by
  induction ps generalizing count with
  | nil =>
    simp only [List.length_nil, countTable, outcome_value]
    cases event count <;> norm_num [indicator]
  | cons p ps ih =>
    simp only [List.length_cons, countTable, PayoffTable.value, ih]
    ring

theorem conjunctionTable_complement (left right : Nat → Bool) (ps qs : List Rat) (count : Nat) :
    (conjunctionTable left right qs.length ps.length count).value (ps ++ qs) false =
      1 - (conjunctionTable left right qs.length ps.length count).value (ps ++ qs) true := by
  induction ps generalizing count with
  | nil => exact countTable_complement (fun n => left count && right n) qs 0
  | cons p ps ih =>
    simp only [List.length_cons, conjunctionTable, List.cons_append, PayoffTable.value, ih]
    ring

end TFNP.GraphicalGame
