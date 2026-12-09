import TFNP.Problems.RestrictedPureCircuit

/-! # Port counts and interaction degree -/

namespace TFNP.RestrictedPureCircuit

open PureCircuit

theorem degree_le_count (gs : List Gate) (v outgoing incoming : Nat)
    (outBound : ∀ g ∈ gs, v ∈ g.inputs → g.outputs.length ≤ outgoing)
    (inBound : ∀ g ∈ gs, v ∈ g.outputs → g.inputs.length ≤ incoming) :
    vertexDegree gs v ≤ outgoing * (gs.flatMap Gate.inputs).count v +
      incoming * (gs.flatMap Gate.outputs).count v := by
  have localBound (g : Gate) (hg : g ∈ gs) :
      degreeContribution v g ≤ outgoing * g.inputs.count v + incoming * g.outputs.count v := by
    unfold degreeContribution
    apply Nat.add_le_add
    · split
      · rename_i h
        have present := List.contains_iff_mem.mp h
        exact (outBound g hg present).trans (Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr present))
      · exact Nat.zero_le _
    · split
      · rename_i h
        have present := List.contains_iff_mem.mp h
        exact (inBound g hg present).trans (Nat.le_mul_of_pos_right _ (List.count_pos_iff.mpr present))
      · exact Nat.zero_le _
  have foldBound (d : Nat) : gs.foldl (fun acc g => acc + degreeContribution v g) d ≤
      d + (outgoing * (gs.flatMap Gate.inputs).count v + incoming * (gs.flatMap Gate.outputs).count v) := by
    clear outBound inBound
    induction gs generalizing d with
    | nil => simp
    | cons g gs ih =>
      have head := localBound g (List.mem_cons_self ..)
      have tail := ih (fun h hm => localBound h (List.mem_cons_of_mem _ hm)) (d + degreeContribution v g)
      simp only [List.foldl_cons, List.flatMap_cons, List.count_append, Nat.mul_add]
      omega
  simpa only [vertexDegree, Nat.zero_add] using foldBound 0

theorem degree_le_of_unique_ports {gs : List Gate} {v outgoing incoming : Nat}
    (inputUnique : (gs.flatMap Gate.inputs).Nodup) (outputUnique : (gs.flatMap Gate.outputs).Nodup)
    (outBound : ∀ g ∈ gs, v ∈ g.inputs → g.outputs.length ≤ outgoing)
    (inBound : ∀ g ∈ gs, v ∈ g.outputs → g.inputs.length ≤ incoming) :
    vertexDegree gs v ≤ outgoing + incoming := by
  apply (degree_le_count _ _ _ _ outBound inBound).trans
  have inputs := List.nodup_iff_count_le_one.mp inputUnique v
  have outputs := List.nodup_iff_count_le_one.mp outputUnique v
  simpa only [Nat.mul_one] using
    Nat.add_le_add (Nat.mul_le_mul_left outgoing inputs) (Nat.mul_le_mul_left incoming outputs)

end TFNP.RestrictedPureCircuit
