import TFNP.Reductions.ConsensusHalvingToTucker.Synthesis
import TFNP.Reductions.ConsensusHalvingToTucker.CellValues

/-! # Reading nearby and antipodal vertices as prefix commands -/

namespace TFNP.ConsensusHalving

open PTime.Encoding

private theorem coordinates_build (x : Instance) (w : Bits) :
    Tucker.coordinates (buildMeshTucker x) w = Tucker.coordinates (gridShape x) w := rfl

theorem near_imbalance (x : Instance) (valid : x.valid = true) (agent : Agent) (present : agent ∈ x.agents)
    (p q : Bits) (near : Tucker.near (buildMeshTucker x) p q = true) :
    |(signedDifference agent (imbalancePartition x p).firstSign (recoverCuts (x, p))).toRat -
      (signedDifference agent (imbalancePartition x q).firstSign (recoverCuts (x, q))).toRat| ≤ x.epsilon.toRat := by
  let pairs := (commands x p).zip (commands x q)
  have same : (commands x p).length = (commands x q).length := by simp only [command_count]
  have left : pairs.map Prod.fst = commands x p := List.map_fst_zip same.le
  have right : pairs.map Prod.snd = commands x q := List.map_snd_zip same.ge
  have count : pairs.length = x.agents.length := by simp [pairs, command_count]
  have close : ∀ pair ∈ pairs, pair.1 ≤ pair.2 + 1 ∧ pair.2 ≤ pair.1 + 1 := by
    intro pair h
    simp only [pairs, commands, List.zip_map, List.mem_map] at h
    obtain ⟨⟨a, b⟩, hab, rfl⟩ := h
    unfold Tucker.near at near
    rw [coordinates_build, coordinates_build] at near
    have adjacent := List.all_eq_true.mp near (a, b) hab
    simp only [Bool.and_eq_true, decide_eq_true_eq] at adjacent
    dsimp
    omega
  have allValid : x.agents.all agentValid = true := by
    simp only [Instance.valid, Bool.and_eq_true] at valid
    exact valid.2
  have agentOK : agent.all Block.valid = true := by
    have h := List.all_eq_true.mp allValid agent present
    simp only [agentValid, Bool.and_eq_true] at h
    exact h.1
  have estimate := paired_commands_imbalance x agent present agentOK pairs close
  dsimp only at estimate
  rw [left, right] at estimate
  exact estimate.trans (mesh_imbalance_le_tolerance x valid pairs.length count.le)

theorem antipodal_commands (x : Instance) (p q : Bits)
    (antipodal : Tucker.antipodalPair (buildMeshTucker x) p q = true) :
    commands x q = (commands x p).map Neg.neg ∧ ∃ c ∈ commands x p, mesh x ≤ c.natAbs := by
  simp only [Tucker.antipodalPair, coordinates_build, Bool.and_eq_true] at antipodal
  let left := Tucker.coordinates (gridShape x) p
  let right := Tucker.coordinates (gridShape x) q
  have lenLeft : left.length = x.agents.length := by simp [left, Tucker.coordinates, gridShape, gridBounds]
  have lenRight : right.length = x.agents.length := by simp [right, Tucker.coordinates, gridShape, gridBounds]
  have lenBounds : (gridBounds x).length = x.agents.length := by simp [gridBounds]
  have bound (k : Nat) (h : k ∈ gridBounds x) : k = 2 * mesh x := by
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp h
    rfl
  have reflected : ∀ a ∈ left.zip right, a.1 + a.2 = 2 * mesh x := by
    intro a ha
    have size : (left.zip right).length = (gridBounds x).length := by simp [lenLeft, lenRight, lenBounds]
    rw [← List.map_fst_zip size.le, List.mem_map] at ha
    obtain ⟨⟨pair, k⟩, present, rfl⟩ := ha
    have value := List.all_eq_true.mp antipodal.1 (pair, k) present
    change (pair.1 + pair.2 == k) = true at value
    rw [beq_iff_eq] at value
    exact value.trans (bound k (List.of_mem_zip present).2)
  let shift (n : Nat) := (n : Int) - (mesh x : Int)
  constructor
  · change right.map shift = (left.map shift).map Neg.neg
    let pairs := left.zip right
    have projectLeft : pairs.map Prod.fst = left := List.map_fst_zip (lenLeft.trans lenRight.symm).le
    have projectRight : pairs.map Prod.snd = right := List.map_snd_zip (lenRight.trans lenLeft.symm).le
    rw [← projectLeft, ← projectRight]
    simp only [List.map_map]
    apply List.map_congr_left
    intro pair present
    have together := reflected pair present
    change (pair.2 : Int) - (mesh x : Int) = -((pair.1 : Int) - (mesh x : Int))
    omega
  · obtain ⟨⟨a, k⟩, present, edge⟩ := List.any_eq_true.mp antipodal.2
    have atBound := bound k (List.of_mem_zip present).2
    refine ⟨shift a, List.mem_map.mpr ⟨a, (List.of_mem_zip present).1, rfl⟩, ?_⟩
    change (a == 0 || a == k) = true at edge
    obtain rfl | rfl := by simpa only [Bool.or_eq_true, beq_iff_eq] using edge
    · simp [shift]
    · have positive : 0 ≤ shift (2 * mesh x) := by dsimp [shift]; omega
      have absVal := Int.natAbs_of_nonneg positive
      rw [atBound]
      dsimp [shift] at absVal ⊢
      omega

end TFNP.ConsensusHalving
