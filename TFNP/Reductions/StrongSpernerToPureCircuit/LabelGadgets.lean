import TFNP.Reductions.StrongSpernerToPureCircuit.Feedback
import TFNP.Reductions.StrongSpernerToPureCircuit.NorGadgets

/-!
# Boolean operations on the pure columns

The labeling evaluator only uses columns whose input bits are pure. The
gate blocks below allocate consecutive wires and compute ordinary Boolean
operations on such inputs. Copying the first operand of NOR keeps its
two inputs distinct, even when a Boolean circuit reuses the same wire.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2, Step 2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.StrongSpernerToPureCircuit

open PureCircuit PTime.Encoding

structure LabelBlock where
  gates : List Gate
  next : Nat
  output : Nat
  deriving Repr, DecidableEq, BinaryEncoding

namespace LabelBlock

def append (a b : LabelBlock) : LabelBlock := ⟨a.gates ++ b.gates, b.next, b.output⟩

structure Wiring (start : Nat) (block : LabelBlock) : Prop where
  advances : start ≤ block.next
  outputBound : block.output < block.next
  outputs : block.gates.flatMap Gate.outputs = List.range' start (block.next - start)
  basis : ∀ g ∈ block.gates, g.baseGate = true
  valid : ∀ g ∈ block.gates, g.wellFormed block.next = true

private theorem extend_gate {g : Gate} {old cap : Nat} (valid : g.wellFormed old = true) (le : old ≤ cap) :
    g.wellFormed cap = true := by
  simp only [Gate.wellFormed, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at valid ⊢
  exact ⟨fun i hi => (valid.1 i hi).trans_le le, valid.2⟩

theorem Wiring.append {start : Nat} {a b : LabelBlock} (first : Wiring start a) (second : Wiring a.next b) :
    Wiring start (a.append b) := by
  refine ⟨first.advances.trans second.advances, second.outputBound, ?_, ?_, ?_⟩
  · rw [LabelBlock.append, List.flatMap_append, first.outputs, second.outputs]
    have split : start + (a.next - start) = a.next := by have := first.advances; omega
    have total : a.next - start + (b.next - a.next) = b.next - start := by
      have := first.advances
      have := second.advances
      omega
    simpa only [split, total] using
      (List.range'_append_1 (s := start) (m := a.next - start) (n := b.next - a.next))
  · intro g inBlock
    exact (List.mem_append.mp inBlock).elim (first.basis g) (second.basis g)
  · intro g inBlock
    exact (List.mem_append.mp inBlock).elim (fun hg => extend_gate (first.valid g hg) second.advances)
      (second.valid g)

def copy (input fresh : Nat) : LabelBlock := ⟨copyGates input fresh (fresh + 5), fresh + 6, fresh + 5⟩

theorem copy_wiring {input fresh : Nat} (ready : input < fresh) : Wiring fresh (copy input fresh) := by
  refine ⟨by simp [copy], by simp [copy], ?_, copyGates_base input fresh (fresh + 5), ?_⟩
  · simp only [copy, copyGates_outputs, Nat.add_sub_cancel_left, List.range'_succ, List.range'_zero,
      List.cons_append, List.nil_append]
  · exact copyGates_wellFormed (cap := fresh + 6) ready (by omega) (by omega) ⟨by omega, by omega⟩

theorem copy_correct (values : List Value) (input fresh : Nat) (v : Bool)
    (given : Gate.read values input = signValue v)
    (accepted : ∀ g ∈ (copy input fresh).gates, g.accepts values = true) :
    Gate.read values (copy input fresh).output = signValue v := by
  have h := copyGates_correct values input fresh (fresh + 5) accepted
  rw [given] at h
  exact (h.resolve_left (by cases v <;> decide)).symm

def negate (input fresh : Nat) : LabelBlock := ⟨notGates input fresh (fresh + 2), fresh + 3, fresh + 2⟩

theorem negate_wiring {input fresh : Nat} (ready : input < fresh) : Wiring fresh (negate input fresh) := by
  refine ⟨by simp [negate], by simp [negate], ?_, ?_, ?_⟩
  · simp only [negate, notGates_outputs, Nat.add_sub_cancel_left, List.range'_succ, List.range'_zero]
  · simp [negate, notGates, Gate.baseGate]
  · exact notGates_wellFormed (cap := fresh + 3) ready (by omega) (by omega) ⟨by omega, by omega⟩

private theorem boolean_not (input : Bool) (output : Value)
    (check : Gate.acceptsNot (signValue input) output = true) : output = signValue (!input) := by
  revert check
  cases input <;> cases output <;> decide

theorem negate_correct (values : List Value) (input fresh : Nat) (v : Bool)
    (given : Gate.read values input = signValue v)
    (accepted : ∀ g ∈ (negate input fresh).gates, g.accepts values = true) :
    Gate.read values (negate input fresh).output = signValue (!v) := by
  have check := notGates_correct values input fresh (fresh + 2) accepted
  rw [given] at check
  exact boolean_not v _ check

def nor (left right fresh : Nat) : LabelBlock :=
  let dup := copy left fresh
  dup.append ⟨[.nor dup.output right dup.next], dup.next + 1, dup.next⟩

theorem nor_wiring {left right fresh : Nat} (l : left < fresh) (r : right < fresh) :
    Wiring fresh (nor left right fresh) := by
  apply (copy_wiring l).append
  change Wiring (fresh + 6) ⟨[.nor (fresh + 5) right (fresh + 6)], fresh + 6 + 1, fresh + 6⟩
  refine ⟨Nat.le_succ _, Nat.lt_succ_self _, ?_, ?_, ?_⟩
  · change [fresh + 6] = List.range' (fresh + 6) (fresh + 6 + 1 - (fresh + 6))
    rw [Nat.add_sub_cancel_left]
    rfl
  · simp [Gate.baseGate]
  · intro g hg
    obtain rfl := List.mem_singleton.mp hg
    simp [Gate.wellFormed, Gate.inputs, Gate.outputs, (show right ≤ fresh + 6 by omega),
      (show fresh + 5 ≠ right by omega), (show right ≠ fresh + 6 by omega)]

private theorem boolean_nor (a b : Bool) (output : Value)
    (check : Gate.acceptsNor (signValue a) (signValue b) output = true) : output = signValue (!(a || b)) := by
  revert check
  cases a <;> cases b <;> cases output <;> decide

theorem nor_correct (values : List Value) (left right fresh : Nat) (a b : Bool)
    (givenL : Gate.read values left = signValue a) (givenR : Gate.read values right = signValue b)
    (accepted : ∀ g ∈ (nor left right fresh).gates, g.accepts values = true) :
    Gate.read values (nor left right fresh).output = signValue (!(a || b)) := by
  have duplicate := copy_correct values left fresh a givenL (fun g hg => accepted g (List.mem_append_left _ hg))
  have check := accepted (.nor (copy left fresh).output right (copy left fresh).next)
    (List.mem_append_right _ (List.mem_cons_self ..))
  change Gate.acceptsNor (Gate.read values (copy left fresh).output) (Gate.read values right)
    (Gate.read values (nor left right fresh).output) = true at check
  rw [duplicate, givenR] at check
  exact boolean_nor a b _ check

def band (left right fresh : Nat) : LabelBlock :=
  let a := negate left fresh
  let b := negate right a.next
  a.append (b.append (nor a.output b.output b.next))

theorem band_wiring {left right fresh : Nat} (l : left < fresh) (r : right < fresh) :
    Wiring fresh (band left right fresh) := by
  have a := negate_wiring l
  have b := negate_wiring (r.trans_le a.advances)
  exact a.append (b.append (nor_wiring (a.outputBound.trans_le b.advances) b.outputBound))

theorem band_correct (values : List Value) (left right fresh : Nat) (a b : Bool)
    (givenL : Gate.read values left = signValue a) (givenR : Gate.read values right = signValue b)
    (accepted : ∀ g ∈ (band left right fresh).gates, g.accepts values = true) :
    Gate.read values (band left right fresh).output = signValue (a && b) := by
  let l := negate left fresh
  let r := negate right l.next
  have a' := negate_correct values left fresh a givenL (fun g hg => accepted g (List.mem_append_left _ hg))
  have b' := negate_correct values right l.next b givenR
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
  have result := nor_correct values l.output r.output r.next (!a) (!b) a' b'
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ hg)))
  have truth : (!(!a || !b)) = (a && b) := by cases a <;> cases b <;> decide
  rw [truth] at result
  exact result

def bor (left right fresh : Nat) : LabelBlock :=
  let block := nor left right fresh
  block.append (negate block.output block.next)

theorem bor_wiring {left right fresh : Nat} (l : left < fresh) (r : right < fresh) :
    Wiring fresh (bor left right fresh) := by
  have n := nor_wiring l r
  exact n.append (negate_wiring n.outputBound)

theorem bor_correct (values : List Value) (left right fresh : Nat) (a b : Bool)
    (givenL : Gate.read values left = signValue a) (givenR : Gate.read values right = signValue b)
    (accepted : ∀ g ∈ (bor left right fresh).gates, g.accepts values = true) :
    Gate.read values (bor left right fresh).output = signValue (a || b) := by
  let block := nor left right fresh
  have n := nor_correct values left right fresh a b givenL givenR
    (fun g hg => accepted g (List.mem_append_left _ hg))
  have r := negate_correct values block.output block.next (!(a || b)) n
    (fun g hg => accepted g (List.mem_append_right _ hg))
  change Gate.read values (negate block.output block.next).output = signValue (a || b)
  simpa only [Bool.not_not] using r

def equalBit (left right fresh : Nat) : LabelBlock :=
  let neither := nor left right fresh
  let onlyRight := nor left neither.output neither.next
  let onlyLeft := nor right neither.output onlyRight.next
  neither.append (onlyRight.append (onlyLeft.append (nor onlyRight.output onlyLeft.output onlyLeft.next)))

theorem equalBit_wiring {left right fresh : Nat} (l : left < fresh) (r : right < fresh) :
    Wiring fresh (equalBit left right fresh) := by
  have a := nor_wiring l r
  have b := nor_wiring (l.trans_le a.advances) a.outputBound
  have c := nor_wiring (r.trans_le (a.advances.trans b.advances)) (a.outputBound.trans_le b.advances)
  exact a.append (b.append (c.append (nor_wiring (b.outputBound.trans_le c.advances) c.outputBound)))

theorem equalBit_correct (values : List Value) (left right fresh : Nat) (a b : Bool)
    (givenL : Gate.read values left = signValue a) (givenR : Gate.read values right = signValue b)
    (accepted : ∀ g ∈ (equalBit left right fresh).gates, g.accepts values = true) :
    Gate.read values (equalBit left right fresh).output = signValue (a == b) := by
  let first := nor left right fresh
  let second := nor left first.output first.next
  let third := nor right first.output second.next
  have p := nor_correct values left right fresh a b givenL givenR
    (fun g hg => accepted g (List.mem_append_left _ hg))
  have q := nor_correct values left first.output first.next a (!(a || b)) givenL p
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
  have r := nor_correct values right first.output second.next b (!(a || b)) givenR p
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hg))))
  have final := nor_correct values second.output third.output third.next _ _ q r (fun g hg =>
    accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hg))))
  have truth : (!((!(a || !(a || b))) || (!(b || !(a || b))))) = (a == b) := by cases a <;> cases b <;> decide
  rw [truth] at final
  exact final

def select (condition yes no fresh : Nat) : LabelBlock :=
  let flipped := negate condition fresh
  let positive := band condition yes flipped.next
  let negative := band flipped.output no positive.next
  flipped.append (positive.append (negative.append (bor positive.output negative.output negative.next)))

theorem select_wiring {condition yes no fresh : Nat} (c : condition < fresh) (y : yes < fresh) (n : no < fresh) :
    Wiring fresh (select condition yes no fresh) := by
  have a := negate_wiring c
  have b := band_wiring (c.trans_le a.advances) (y.trans_le a.advances)
  have d := band_wiring (a.outputBound.trans_le b.advances) (n.trans_le (a.advances.trans b.advances))
  exact a.append (b.append (d.append (bor_wiring (b.outputBound.trans_le d.advances) d.outputBound)))

theorem select_correct (values : List Value) (condition yes no fresh : Nat) (c a b : Bool)
    (givenC : Gate.read values condition = signValue c)
    (givenY : Gate.read values yes = signValue a) (givenN : Gate.read values no = signValue b)
    (accepted : ∀ g ∈ (select condition yes no fresh).gates, g.accepts values = true) :
    Gate.read values (select condition yes no fresh).output = signValue (if c then a else b) := by
  let flipped := negate condition fresh
  let positive := band condition yes flipped.next
  let negative := band flipped.output no positive.next
  have h := negate_correct values condition fresh c givenC (fun g hg => accepted g (List.mem_append_left _ hg))
  have p := band_correct values condition yes flipped.next c a givenC givenY
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
  have n := band_correct values flipped.output no positive.next (!c) b h givenN
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hg))))
  have result := bor_correct values positive.output negative.output negative.next _ _ p n (fun g hg =>
    accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hg))))
  have truth : (c && a || !c && b) = (if c then a else b) := by cases c <;> simp
  rw [truth] at result
  exact result

end LabelBlock

end TFNP.StrongSpernerToPureCircuit
