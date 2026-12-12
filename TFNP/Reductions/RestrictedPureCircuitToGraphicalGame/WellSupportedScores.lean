import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.GadgetFamilies
import TFNP.Data.GraphicalGame.PureEvents

/-! # Pure-action payoffs of the well-supported gadgets -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame BernoulliCount

def wsneProbability (copies : Nat) (p : Nat → Rat) (node : Nat) : Rat :=
  p ((wsneGadgets copies).slot node 0)

theorem wsne_inputs (copies node : Nat) :
    (wsneGadgets copies).inputs node = [(wsneGadgets copies).slot node 0] := rfl

def copiedProbabilities (copies : Nat) (p : Nat → Rat) (node : Nat) : List Rat :=
  ((wsneGadgets copies).purifyInputs node).map p

theorem wsne_copies_nonempty (copies : Nat) (positive : 0 < copies) :
    (wsneGadgets copies).copies.isEmpty = false := by
  cases copies with
  | zero => omega
  | succ => rfl

theorem copiedProbabilities_length (copies : Nat) (positive : 0 < copies) (p : Nat → Rat)
    (node : Nat) : (copiedProbabilities copies p node).length = copies := by
  have nonzero := positive.ne'
  simp [copiedProbabilities, Gadgets.purifyWidth, wsneGadgets, nonzero]

theorem wsne_not_scores (copies : Nat) (p : Nat → Rat) (input out : Nat) :
    (gatePlayer (wsneGadgets copies) out (.not input out)).value p false = wsneProbability copies p input ∧
      (gatePlayer (wsneGadgets copies) out (.not input out)).value p true =
        1 - wsneProbability copies p input := by
  simp only [gatePlayer, Player.value, wsne_inputs, List.map_cons, List.map_nil, wsneProbability]
  norm_num [wsneGadgets, countTable, outcome, PayoffTable.value]

theorem wsne_and_scores (copies : Nat) (p : Nat → Rat) (a b out : Nat) :
    let prob := wsneProbability copies p a * wsneProbability copies p b
    (gatePlayer (wsneGadgets copies) out (.and a b out)).value p false = 1 - prob ∧
      (gatePlayer (wsneGadgets copies) out (.and a b out)).value p true = prob := by
  simp only [gatePlayer, Player.value, wsne_inputs, List.map_cons, List.map_nil,
    List.cons_append, List.nil_append, wsneProbability]
  constructor <;> norm_num [wsneGadgets, countTable, outcome, PayoffTable.value]
  ring

theorem wsne_purify_low_scores (copies : Nat) (positive : 0 < copies) (p : Nat → Rat)
    (input low high : Nat) :
    let prob := (copiedProbabilities copies p input).prod
    (gatePlayer (wsneGadgets copies) low (.purify input low high)).value p false = 1 - prob ∧
      (gatePlayer (wsneGadgets copies) low (.purify input low high)).value p true = prob := by
  let ps := copiedProbabilities copies p input
  have width : ps.length = copies := copiedProbabilities_length copies positive p input
  have first := countTable_complement (· == copies) ps 0
  have second := countTable_value (· == copies) ps 0 true
  simp only [width, Nat.zero_add, beq_true] at first second
  have prob : expect ps (fun n => indicator (n == copies)) = ps.prod := by
    rw [← width]
    exact expect_all_successes ps
  rw [prob] at second
  simp only [gatePlayer, beq_self_eq_true, ↓reduceIte, Player.value, wsneGadgets]
  change (countTable (· == copies) copies 0).value ps false = 1 - ps.prod ∧
    (countTable (· == copies) copies 0).value ps true = ps.prod
  exact ⟨first.trans (congrArg (1 - ·) second), second⟩

private theorem expect_some_success (ps : List Rat) :
    expect ps (fun n => indicator (n != 0)) = 1 - (ps.map (fun p => 1 - p)).prod := by
  have comp : expect ps (fun n => indicator (n != 0)) + expect ps (fun n => indicator (n == 0)) = 1 := by
    rw [← expect_add, ← expect_const ps 1]
    apply expect_congr
    intro n _
    cases n <;> norm_num [indicator]
  rw [expect_no_successes] at comp
  linarith

theorem wsne_purify_high_scores (copies : Nat) (positive : 0 < copies) (p : Nat → Rat)
    (input low high : Nat) (distinct : high ≠ low) :
    let prob := ((copiedProbabilities copies p input).map (fun p => 1 - p)).prod
    (gatePlayer (wsneGadgets copies) high (.purify input low high)).value p false = prob ∧
      (gatePlayer (wsneGadgets copies) high (.purify input low high)).value p true = 1 - prob := by
  let ps := copiedProbabilities copies p input
  have width : ps.length = copies := copiedProbabilities_length copies positive p input
  have first := countTable_complement (· != 0) ps 0
  have second := countTable_value (· != 0) ps 0 true
  simp only [width, Nat.zero_add, beq_true, expect_some_success] at first second
  have separated : (high == low) = false := Bool.eq_false_iff.mpr
    (fun same => distinct (beq_iff_eq.mp same))
  simp only [gatePlayer, separated, Bool.false_eq_true, ↓reduceIte, Player.value, wsneGadgets]
  change (countTable (· != 0) copies 0).value ps false = (ps.map (fun p => 1 - p)).prod ∧
    (countTable (· != 0) copies 0).value ps true = 1 - (ps.map (fun p => 1 - p)).prod
  exact ⟨by rw [first, second, sub_sub_cancel], second⟩

end TFNP.RestrictedPureCircuitToGraphicalGame
