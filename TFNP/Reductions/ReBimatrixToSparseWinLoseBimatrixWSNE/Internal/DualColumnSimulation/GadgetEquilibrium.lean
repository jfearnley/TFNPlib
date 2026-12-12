import TFNP.Reductions.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation.Payoffs

/-!
# Equilibrium in a dual column gadget

The probability of the sum column equals the total probability of the two
part columns up to the WSNE tolerance. A retained part has a supported
trigger carrying its original column payoff.

## References

Batziou, Fearnley, Ghosh and Savani, Appendix F, Lemmas 30–32 of
[The Complexity of Sparse Win-Lose Bimatrix Games](https://arxiv.org/html/2602.18380v2#A6).
-/

namespace TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation

open Polymatrix

abbrev rowsFor (rows columns : Nat) (a : PayoffMatrix) : List RowAction :=
  rowActions (pairs rows columns a) rows

abbrev columnsFor (rows columns : Nat) (a : PayoffMatrix) : List ColumnAction :=
  columnActions (pairs rows columns a) (untouchedColumns (pairs rows columns a) columns)

abbrev SimulationEquilibrium (rows columns : Nat) (a b : PayoffMatrix) (ε : Rat)
    (x : RowAction → Rat) (y : ColumnAction → Rat) : Prop :=
  TableEquilibrium (rowsFor rows columns a) (columnsFor rows columns a) (leftPayoff a) (rightPayoff b) ε x y

variable {rows columns : Nat} {a b : PayoffMatrix} {ε : Rat}
variable {x : RowAction → Rat} {y : ColumnAction → Rat} {p : Pair}

theorem gadget_mem (hp : p ∈ pairs rows columns a) (side second : Bool) :
    RowAction.gadget p.row side second ∈ rowsFor rows columns a :=
  (rowAction_mem_iff _ _ _).mpr ⟨p, hp, rfl⟩

theorem part_mem (hp : p ∈ pairs rows columns a) (side : Bool) :
    ColumnAction.part p side ∈ columnsFor rows columns a :=
  (columnAction_mem_iff _ _ _).mpr hp

theorem sum_mem (hp : p ∈ pairs rows columns a) : ColumnAction.sum p.row ∈ columnsFor rows columns a :=
  (columnAction_mem_iff _ _ _).mpr ⟨p, hp, rfl⟩

theorem trigger_mem (hp : p ∈ pairs rows columns a) (side : Bool) :
    ColumnAction.trigger p side ∈ columnsFor rows columns a :=
  (columnAction_mem_iff _ _ _).mpr hp

theorem column_zero_of_payoff_zero (eq : SimulationEquilibrium rows columns a b ε x y)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    {c : ColumnAction} (hc : c ∈ columnsFor rows columns a)
    (zero : tablePayoff (rowsFor rows columns a) x (rightPayoff b c) = 0) : y c = 0 := by
  obtain ⟨j, hj, above⟩ := alternative
  apply le_antisymm _ (eq.rightNonnegative c hc)
  by_contra! positive
  have gap := eq.rightDeviation c hc j hj positive
  rw [zero, sub_zero] at gap
  exact (not_lt_of_ge gap) above

theorem part_positive_gadget (eq : SimulationEquilibrium rows columns a b ε x y)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (hp : p ∈ pairs rows columns a) (side : Bool) (positive : 0 < y (.part p side)) :
    0 < x (.gadget p.row side false) := by
  by_contra! noGadget
  have zero := le_antisymm noGadget (eq.leftNonnegative _ (gadget_mem hp side false))
  have stopped := column_zero_of_payoff_zero eq alternative (part_mem hp side)
    ((part_columnPayoff hp b x side).trans zero)
  linarith

theorem sum_column_balanced (eq : SimulationEquilibrium rows columns a b ε x y)
    (nonnegative : 0 ≤ ε)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (hp : p ∈ pairs rows columns a) :
    |y (.sum p.row) - (y (.part p false) + y (.part p true))| ≤ ε := by
  have payFalse (side : Bool) := gadget_rowPayoff hp (untouchedColumns (pairs rows columns a) columns) y side false
  have payTrue (side : Bool) := gadget_rowPayoff hp (untouchedColumns (pairs rows columns a) columns) y side true
  have nonnegFalse := eq.rightNonnegative _ (part_mem hp false)
  have nonnegTrue := eq.rightNonnegative _ (part_mem hp true)
  apply abs_le.mpr
  constructor
  · by_contra! high
    have stop (side : Bool) : y (.part p side) = 0 := by
      apply le_antisymm _ (eq.rightNonnegative _ (part_mem hp side))
      by_contra! positive
      have plays := part_positive_gadget eq alternative hp side positive
      have gap := eq.leftDeviation _ (gadget_mem hp side false) _ (gadget_mem hp side true) plays
      rw [payTrue side, payFalse side] at gap
      simp only [ite_true, ite_false, Bool.false_eq_true] at gap
      linarith
    rw [stop false, stop true] at high
    linarith [eq.rightNonnegative _ (sum_mem hp)]
  · by_contra! high
    have stop (side : Bool) : x (.gadget p.row side true) = 0 := by
      apply le_antisymm _ (eq.leftNonnegative _ (gadget_mem hp side true))
      by_contra! plays
      have gap := eq.leftDeviation _ (gadget_mem hp side true) _ (gadget_mem hp side false) plays
      rw [payTrue side, payFalse side] at gap
      simp only [ite_true, ite_false, Bool.false_eq_true] at gap
      linarith
    have value := sum_columnPayoff hp b x
    rw [stop false, stop true, add_zero] at value
    rw [column_zero_of_payoff_zero eq alternative (sum_mem hp) value] at high
    linarith

theorem retained_part_plays_trigger (eq : SimulationEquilibrium rows columns a b ε x y)
    (nonnegative : 0 ≤ ε)
    (alternative : ∃ j ∈ columnsFor rows columns a, ε < tablePayoff (rowsFor rows columns a) x (rightPayoff b j))
    (hp : p ∈ pairs rows columns a) (side : Bool) (positive : 0 < y (.part p side))
    (kept : 3 * ε ≤ y (.part p side))
    (witness : 2 * y (.sum p.row) ≤
      tablePayoff (columnsFor rows columns a) y (leftPayoff a (.original p.row))) :
    0 < y (.trigger p side) := by
  have rowMem : RowAction.original p.row ∈ rowsFor rows columns a :=
    (rowAction_mem_iff _ _ _).mpr (pairs_info hp).1
  have plays := part_positive_gadget eq alternative hp side positive
  have balanced := (abs_le.mp (sum_column_balanced eq nonnegative alternative hp)).1
  have strict : ε < y (.sum p.row) := by
    have sideBound : y (.part p side) ≤ y (.part p false) + y (.part p true) := by
      cases side
      · linarith [eq.rightNonnegative _ (part_mem hp true)]
      · linarith [eq.rightNonnegative _ (part_mem hp false)]
    by_cases zero : ε = 0
    · linarith
    · have epsPos : 0 < ε := lt_of_le_of_ne nonnegative (Ne.symm zero)
      linarith
  by_contra! stop
  have triggerZero := le_antisymm stop (eq.rightNonnegative _ (trigger_mem hp side))
  have gap := eq.leftDeviation _ (gadget_mem hp side false) _ rowMem plays
  rw [gadget_rowPayoff hp (untouchedColumns (pairs rows columns a) columns) y side false, triggerZero] at gap
  simp only [Bool.false_eq_true, ite_false, add_zero] at gap
  linarith

end TFNP.ReBimatrixToSparseWinLoseBimatrixWSNE.Internal.DualColumnSimulation
