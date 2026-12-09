import TFNP.Reductions.StrongSpernerToPureCircuit.LowerGate

/-!
# StrongSperner boundary labels

In a thermometer block, a false first bit means the coordinate is zero.
A true last unary bit means the coordinate is at the upper face. The
boundary gate block implements the corresponding label overrides.
-/

namespace TFNP.StrongSpernerToPureCircuit.LabelBlock

open PureCircuit

def boundaryWidth : Nat := 29

def boundaryLabel (first last raw fresh : Nat) : LabelBlock :=
  let bottom := negate first fresh
  let belowTop := negate last bottom.next
  let keepRaw := band belowTop.output raw belowTop.next
  bottom.append (belowTop.append (keepRaw.append (bor bottom.output keepRaw.output keepRaw.next)))

theorem boundaryLabel_next (first last raw fresh : Nat) :
    (boundaryLabel first last raw fresh).next = fresh + boundaryWidth := rfl

theorem boundaryLabel_output (first last raw fresh : Nat) :
    (boundaryLabel first last raw fresh).output = fresh + (boundaryWidth - 1) := rfl

theorem boundaryLabel_wiring {first last raw fresh : Nat} (f : first < fresh) (l : last < fresh) (r : raw < fresh) :
    Wiring fresh (boundaryLabel first last raw fresh) := by
  have bottom := negate_wiring f
  have top := negate_wiring (l.trans_le bottom.advances)
  have inner := band_wiring top.outputBound (r.trans_le (bottom.advances.trans top.advances))
  exact bottom.append (top.append (inner.append
    (bor_wiring (bottom.outputBound.trans_le (top.advances.trans inner.advances)) inner.outputBound)))

theorem boundaryLabel_correct (values : List Value) (first last raw fresh : Nat) (f l r : Bool)
    (atFirst : Gate.read values first = signValue f) (atLast : Gate.read values last = signValue l)
    (rawLabel : Gate.read values raw = signValue r)
    (accepted : ∀ g ∈ (boundaryLabel first last raw fresh).gates, g.accepts values = true) :
    Gate.read values (boundaryLabel first last raw fresh).output =
      signValue (if !f then true else if l then false else r) := by
  let bottom := negate first fresh
  let belowTop := negate last bottom.next
  let keepRaw := band belowTop.output raw belowTop.next
  have b := negate_correct values first fresh f atFirst (fun g hg => accepted g (List.mem_append_left _ hg))
  have t := negate_correct values last bottom.next l atLast
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_left _ hg)))
  have rawOk := band_correct values belowTop.output raw belowTop.next (!l) r t rawLabel
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_left _ hg))))
  have output := bor_correct values bottom.output keepRaw.output keepRaw.next (!f) (!l && r) b rawOk
    (fun g hg => accepted g (List.mem_append_right _ (List.mem_append_right _ (List.mem_append_right _ hg))))
  have truth : (!f || (!l && r)) = (if !f then true else if l then false else r) := by
    cases f <;> cases l <;> rfl
  rw [truth] at output
  exact output

end TFNP.StrongSpernerToPureCircuit.LabelBlock
