import TFNP.Reductions.StrongSpernerToPureCircuit.Selection

/-!
# Thermometer inputs from pure columns

A pure column encodes a coordinate by the number of ones. Sorting it in
descending order and appending a zero gives the thermometer input expected
by the StrongSperner labeling circuit.

## References

Deligkas, Fearnley, Hollender and Melissourgos, §3.2, Step 2 of
[Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/

namespace TFNP.PureCircuit

theorem SortCheck.pure_outputs {xs sorted : List Value} (checked : SortCheck xs sorted)
    (pure : ∀ v ∈ xs, v ≠ .indeterminate) : ∀ v ∈ sorted, v ≠ .indeterminate := by
  intro v hv
  obtain ⟨i, hi, result⟩ := List.mem_iff_getElem.mp hv
  have length := checked.refines.length_eq
  have hj : i < (sortIdeal xs).length := length.symm ▸ hi
  have ideal := pure _ ((sortIdeal_perm xs).mem_iff.mp (List.getElem_mem hj))
  have refineBit := checked.refines.get hj hi
  change (sortIdeal xs)[i] = .indeterminate ∨ (sortIdeal xs)[i] = sorted[i] at refineBit
  rw [result] at refineBit
  exact (refineBit.resolve_left ideal) ▸ ideal

private theorem pure_counts (xs : List Value) (pure : ∀ v ∈ xs, v ≠ .indeterminate) :
    xs.length = xs.count .one + xs.count .zero := by
  have inverse : xs.countP (fun v => decide (¬(v == Value.one) = true)) = xs.count .zero := by
    rw [List.count_eq_countP]
    apply List.countP_congr
    intro v hv
    cases v with
    | zero => decide
    | one => decide
    | indeterminate => exact (pure _ hv rfl).elim
  rw [List.length_eq_countP_add_countP (· == .one), inverse, ← List.count_eq_countP]

theorem SortCheck.thermometer {xs sorted : List Value} (solves : SortCheck xs sorted)
    (pure : ∀ v ∈ xs, v ≠ .indeterminate) :
    sorted.reverse.map (· == .one) ++ [false] =
      (List.range (xs.length + 1)).map (fun i => decide (i < xs.count .one)) := by
  have length : sorted.length = xs.length := solves.refines.length_eq.symm.trans (sortIdeal_perm xs).length_eq
  have counts := pure_counts xs pure
  apply List.ext_getElem
  · simp only [List.length_append, List.length_map, List.length_reverse, List.length_cons, List.length_nil,
      List.length_range, length]
  · intro i hi hj
    rw [List.getElem_map, List.getElem_range]
    by_cases inside : i < xs.length
    · have rev : i < sorted.reverse.length := by simpa only [List.length_reverse, length] using inside
      rw [List.getElem_append_left (by simpa only [List.length_map] using rev), List.getElem_map,
        List.getElem_reverse]
      let target := sorted.length - 1 - i
      have bound : target < xs.length := by unfold target; omega
      have sw : target < sorted.length := by omega
      have read := List.getElem?_eq_getElem (l := sorted) sw
      change (sorted[target] == Value.one) = decide (i < xs.count .one)
      by_cases one : i < xs.count .one
      · have value := solves.one_at (i := target) (by unfold target; omega) bound
        simp only [Gate.read, read, Option.getD_some] at value
        exact (congrArg (· == Value.one) value).trans (decide_eq_true one).symm
      · have value := solves.zero_at (i := target) (by unfold target; omega)
        simp only [Gate.read, read, Option.getD_some] at value
        exact (congrArg (· == Value.one) value).trans (decide_eq_false one).symm
    · have outside : sorted.length ≤ i := by omega
      rw [List.getElem_append_right (by simpa only [List.length_map, List.length_reverse] using outside)]
      have limit : i < xs.length + 1 := by simpa only [List.length_map, List.length_range] using hj
      have atEnd : i = sorted.length := by omega
      have notOne : ¬ i < xs.count .one := by omega
      rw [decide_eq_false notOne]
      simp only [atEnd, List.length_map, List.length_reverse, Nat.sub_self,
        List.getElem_cons_zero]

end TFNP.PureCircuit
