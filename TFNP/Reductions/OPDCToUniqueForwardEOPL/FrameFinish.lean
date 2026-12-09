import TFNP.Reductions.OPDCToUniqueForwardEOPL.FrontierClock

/-! # Finishing a scheduled OPDC slice -/

namespace TFNP.OPDC.SliceWalk

def finishFrame (x : Instance) (i : Nat) : SliceProgress → Except Answer GridPoint
  | .search b => .error (b.violation x i)
  | .solved p => .ok p

private theorem initial_span {x : Instance} {i : Nat} (axis : i < x.bounds.length) :
    Bracket.initial.right x i - Bracket.initial.left i ≤ 2 ^ rounds x := by
  have limit := GridCoordinates.bound_fits (List.getElem_mem axis)
  rw [GridCoordinates.slotTicks_length] at limit
  change x.bounds[i] < 2 ^ x.slotWidth at limit
  have positive : 0 < 2 ^ x.slotWidth := Nat.two_pow_pos _
  simp only [Bracket.initial, Bracket.left, Bracket.right, digit, List.getElem?_eq_getElem axis,
    Option.getD_some, Nat.sub_zero, rounds, Nat.pow_succ]
  omega

theorem finishFrame_correct {x : Instance} {i : Nat} {suffix : List Nat} {state : SliceProgress}
    {log : List GridPoint} (valid : x.valid = true) (axis : i < x.bounds.length)
    (length : log.length = rounds x) (checked : replay x i suffix (.search .initial) log = some state) :
    match finishFrame x i state with
    | .ok p => InGrid x p ∧ fixedAt x (i+1) p = true ∧ p.drop (i+1) = suffix
    | .error answer => IsSolution x answer := by
  have initial : SliceProgress.Checked x i suffix (.search Bracket.initial) := Bracket.initial_checked x i suffix
  have stateOK := replay_checked initial checked
  cases state with
  | search current =>
    have tight := replay_exhausted initial (length.symm ▸ initial_span axis) checked
    exact Bracket.violation_correct valid axis stateOK tight
  | solved p =>
    exact ⟨stateOK.1.1, (fixedAt_succ_iff x i p axis).mpr ⟨stateOK.1.2.1, stateOK.2⟩, stateOK.1.2.2⟩

end TFNP.OPDC.SliceWalk
