import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Layout
import TFNP.Data.GraphicalGame.BinaryTables
import TFNP.Reductions.RestrictedPureCircuitToGraphicalGame.Recovery

/-! # Win-lose gadget families for Nash and well-supported equilibria -/

namespace TFNP.RestrictedPureCircuitToGraphicalGame

open GraphicalGame

def wsneGadgets (copies : Nat) : Gadgets where
  primary := [()]
  copies := List.replicate copies ()
  negation := countTable (· == 0) 1 0
  conjunction := countTable (· == 2) 2 0
  purifyLow := countTable (· == copies) copies 0
  purifyHigh := countTable (· != 0) copies 0

def majority (width votes : Nat) : Bool := 2 * votes > width

def passes (width : Nat) (threshold : Rat) (votes : Nat) : Bool :=
  threshold * width < (votes : Rat)

def nashGadgets (width : Nat) (margin : Rat) : Gadgets where
  primary := List.replicate width ()
  copies := []
  negation := countTable (fun votes => !majority width votes) width 0
  conjunction := conjunctionTable (majority width) (majority width) width width 0
  purifyLow := countTable (passes width (1 / 2 - margin / 2)) width 0
  purifyHigh := countTable (passes width (1 / 2 + margin / 2)) width 0

theorem wsneGadgets_valid (copies : Nat) (positive : 0 < copies) : (wsneGadgets copies).Valid := by
  have nonempty : (List.replicate copies ()).isEmpty = false := by
    cases copies with
    | zero => omega
    | succ => simp
  constructor
  · change 0 < 1; decide
  · exact countTable_valid _ _ _
  · exact countTable_valid _ _ _
  · simpa only [Gadgets.purifyWidth, wsneGadgets, nonempty, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
      using countTable_valid (· == copies) copies 0
  · simpa only [Gadgets.purifyWidth, wsneGadgets, nonempty, Bool.false_eq_true, ↓reduceIte, List.length_replicate]
      using countTable_valid (· != 0) copies 0

theorem nashGadgets_valid (width : Nat) (margin : Rat) (positive : 0 < width) :
    (nashGadgets width margin).Valid := by
  constructor
  · simpa only [nashGadgets, List.length_replicate] using positive
  · simpa only [nashGadgets, List.length_replicate] using countTable_valid
      (fun votes => !majority width votes) width 0
  · simpa only [nashGadgets, List.length_replicate] using
      conjunctionTable_valid (majority width) (majority width) width width 0
  · simpa only [nashGadgets, Gadgets.purifyWidth, List.isEmpty_nil, ite_true, List.length_replicate]
      using countTable_valid (passes width (1 / 2 - margin / 2)) width 0
  · simpa only [nashGadgets, Gadgets.purifyWidth, List.isEmpty_nil, ite_true, List.length_replicate]
      using countTable_valid (passes width (1 / 2 + margin / 2)) width 0

structure Gadgets.WinLose (g : Gadgets) : Prop where
  negation : g.negation.winLose = true
  conjunction : g.conjunction.winLose = true
  low : g.purifyLow.winLose = true
  high : g.purifyHigh.winLose = true

theorem wsneGadgets_winLose (copies : Nat) : (wsneGadgets copies).WinLose :=
  ⟨countTable_winLose _ _ _, countTable_winLose _ _ _,
    countTable_winLose _ _ _, countTable_winLose _ _ _⟩

theorem nashGadgets_winLose (width : Nat) (margin : Rat) : (nashGadgets width margin).WinLose :=
  ⟨countTable_winLose _ _ _, conjunctionTable_winLose _ _ _ _ _,
    countTable_winLose _ _ _, countTable_winLose _ _ _⟩

def wsneDecoder (copies : Nat) : Decoder :=
  ⟨(wsneGadgets copies).primary, (wsneGadgets copies).copies, Rational.zero, Rational.one⟩

def ratEncoding (q : Rat) : Rational := ⟨q.num, q.den⟩

@[simp] theorem ratEncoding_toRat (q : Rat) : (ratEncoding q).toRat = q := Rat.mkRat_self q

def nashDecoder (width : Nat) (margin : Rat) : Decoder :=
  ⟨(nashGadgets width margin).primary, (nashGadgets width margin).copies,
    ratEncoding (1 / 2 - margin), ratEncoding (1 / 2 + margin)⟩

end TFNP.RestrictedPureCircuitToGraphicalGame
