import TFNP.Reductions.PaddedUniqueForwardEOPLToOPDC.DirectionProgram

/-! # Locating the partially fixed vertex block of an OPDC slice -/

namespace TFNP.PaddedLineBisection

def flattenBlocks (blocks : List Bits) : Bits := blocks.reverse.flatten

@[simp] theorem flattenBlocks_cons (head : Bits) (tail : List Bits) :
    flattenBlocks (head :: tail) = flattenBlocks tail ++ head := by
  simp [flattenBlocks]

theorem flattenBlocks_length {blocks : List Bits} {width : Nat} (sized : ∀ b ∈ blocks, b.length = width) :
    (flattenBlocks blocks).length = blocks.length * width := by
  induction blocks with
  | nil => simp [flattenBlocks]
  | cons head tail ih =>
    rw [flattenBlocks_cons, List.length_append, sized head List.mem_cons_self,
      ih (fun b hb => sized b (List.mem_cons_of_mem _ hb)), List.length_cons, Nat.succ_mul]

theorem blocks_flatten_injective {left right : List Bits} {width : Nat}
    (leftSized : ∀ b ∈ left, b.length = width) (rightSized : ∀ b ∈ right, b.length = width)
    (count : left.length = right.length) (flat : flattenBlocks left = flattenBlocks right) : left = right := by
  induction left generalizing right with
  | nil => exact List.length_eq_zero_iff.mp count.symm |>.symm
  | cons head tail ih =>
    cases right with
    | nil => simp at count
    | cons other rest =>
      have sizedTail (b) (member : b ∈ tail) := leftSized b (List.mem_cons_of_mem _ member)
      have sizedRest (b) (member : b ∈ rest) := rightSized b (List.mem_cons_of_mem _ member)
      simp only [flattenBlocks_cons] at flat
      have heads : head.length = other.length := (leftSized _ List.mem_cons_self).trans (rightSized _ List.mem_cons_self).symm
      obtain ⟨tails, commonHead⟩ := List.append_inj' flat heads
      rw [commonHead, ih sizedTail sizedRest (Nat.succ.inj count) tails]

theorem lowerBlocks_fixed {low target high highTarget : Bits} {cut : Nat}
    (sameWidth : low.length = target.length) (fixed : (low ++ high).take cut = (target ++ highTarget).take cut) :
    low.take cut = target.take cut := by
  have short := congrArg (List.take low.length) fixed
  by_cases within : cut ≤ low.length
  · rw [List.take_append_of_le_length within, List.take_append_of_le_length (sameWidth ▸ within)] at fixed
    exact fixed
  · have past : low.length ≤ cut := by omega
    rw [List.take_take, List.take_take, min_eq_left past, List.take_left, List.take_left' sameWidth.symm] at short
    rw [List.take_of_length_le past, List.take_of_length_le (sameWidth ▸ past)]
    exact short

theorem upperBlock_fixed {low target high highTarget : Bits} {cut : Nat}
    (sameWidth : low.length = target.length) (fixed : (low ++ high).take cut = (target ++ highTarget).take cut) :
    high.take (cut - low.length) = highTarget.take (cut - low.length) := by
  have above := congrArg (List.drop low.length) fixed
  rw [List.drop_take, List.drop_take, List.drop_left, List.drop_left' sameWidth.symm] at above
  exact above

theorem aboveCut_agrees {p q low high : Bits} {cut : Nat} (sameWidth : p.length = q.length)
    (agrees : (p ++ low).drop cut = (q ++ high).drop cut) : low.drop (cut - p.length) = high.drop (cut - p.length) := by
  rw [List.drop_append, List.drop_append, ← sameWidth] at agrees
  exact (List.append_inj agrees (by simp [List.length_drop, sameWidth])).2

theorem commonBlock_preserves_slice {p q high : Bits} {cut : Nat} (sameWidth : p.length = q.length)
    (agrees : (p ++ high).drop cut = (q ++ high).drop cut) : p.drop cut = q.drop cut := by
  rw [List.drop_append, List.drop_append, ← sameWidth] at agrees
  exact List.append_cancel_right agrees

theorem differingBlock_hits_slice {left right p q : Bits} {cut : Nat}
    (sameWidth : left.length = right.length) (different : p ≠ q)
    (agrees : (left ++ p).drop cut = (right ++ q).drop cut) : left.length < cut := by
  have equalAbove := aboveCut_agrees sameWidth agrees
  by_contra! before
  simp only [Nat.sub_eq_zero_of_le before, List.drop_zero, different] at equalAbove

end TFNP.PaddedLineBisection
