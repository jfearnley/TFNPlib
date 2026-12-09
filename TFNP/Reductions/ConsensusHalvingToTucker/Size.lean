import TFNP.Reductions.ConsensusHalvingToTucker.Color

/-! # Encoding bounds for the Consensus Halving mesh and recovered cuts -/

namespace TFNP.ConsensusHalving

private theorem fold_density_bound (blocks : Agent) (start limit : Nat)
    (fits : ∀ b ∈ blocks, b.density.numerator.natAbs ≤ limit) :
    blocks.foldl (fun acc b => acc + b.density.numerator.natAbs) start ≤ start + limit * agentSize blocks := by
  induction blocks generalizing start with
  | nil => simp [agentSize, listEncodingSize]
  | cons b rest ih =>
    have head := fits b (by simp)
    have tail := ih (start + b.density.numerator.natAbs) (fun c hc => fits c (by simp [hc]))
    have extra := Nat.mul_le_mul_left limit (show 1 ≤ 3 + b.encodedLength by omega)
    simp only [agentSize, listEncodingSize, Nat.mul_add, List.foldl_cons] at tail ⊢
    omega

private theorem density_le_mul_size (x : Instance) : densityBound x ≤ (2 ^ x.size) * x.size := by
  have member_size (agent : Agent) (b : Block) (inAgent : agent ∈ x.agents) (inBlock : b ∈ agent) :
      b.density.encodedLength ≤ x.size := by
    have elem {α : Type} (size : α → Nat) (xs : List α) (a : α) (h : a ∈ xs) :
        size a ≤ listEncodingSize size xs := by
      induction xs with
      | nil => simp at h
      | cons first rest ih =>
        obtain eq | contained := List.mem_cons.mp h
        · subst first
          simp only [listEncodingSize]
          omega
        · have smaller := ih contained
          simp only [listEncodingSize]
          omega
    have fieldBound : b.density.encodedLength ≤ b.encodedLength := by
      simp only [Block.encodedLength]
      omega
    have blockBound : b.encodedLength ≤ agentSize agent := elem Block.encodedLength agent b inBlock
    have agentBound : listEncodingSize agentSize x.agents ≤ x.size := by simp [Instance.size]; omega
    exact fieldBound.trans (blockBound.trans ((elem agentSize x.agents agent inAgent).trans agentBound))
  have foldAgents (agents : List Agent) (start : Nat) (contained : ∀ a ∈ agents, a ∈ x.agents) :
      agents.foldl (fun total agent => agent.foldl (fun acc b => acc + b.density.numerator.natAbs) total) start ≤
        start + 2 ^ x.size * listEncodingSize agentSize agents := by
    induction agents generalizing start with
    | nil => simp [listEncodingSize]
    | cons a rest ih =>
      have head := fold_density_bound a start (2 ^ x.size) (fun b hb =>
        (RationalCircuit.fieldBounds b.density _ (member_size a b (contained a (by simp)) hb)).1)
      have tail := ih (a.foldl (fun acc b => acc + b.density.numerator.natAbs) start)
        (fun a ha => contained a (by simp [ha]))
      simp only [List.foldl_cons, listEncodingSize, Nat.mul_add] at head tail ⊢
      omega
  unfold densityBound
  have fold := foldAgents x.agents 0 (fun _ h => h)
  exact (Nat.zero_add _ ▸ fold).trans (Nat.mul_le_mul_left _ (by simp [Instance.size]; omega))

theorem mesh_size (x : Instance) : mesh x ≤ 2 ^ (4 * x.size + 4) := by
  let b := 2 ^ x.size
  have count : x.size ≤ b := by dsimp [b]; exact Nat.le_of_lt (Nat.lt_two_pow_self (n := x.size))
  have agents := (agents_le_size x).trans count
  have density : densityBound x ≤ b * b := (density_le_mul_size x).trans (Nat.mul_le_mul_left b count)
  have denominator : x.epsilon.denominator ≤ b :=
    (RationalCircuit.fieldBounds x.epsilon _ (by simp [Instance.size])).2
  have bound := Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left 2 agents) density) denominator
  have fourth : 0 < b ^ 4 := by positivity
  calc
    mesh x ≤ 1 + 2 * b * (b * b) * b := Nat.add_le_add_left bound 1
    _ ≤ 16 * b ^ 4 := by ring_nf at fourth ⊢; omega
    _ = 2 ^ (4 * x.size + 4) := by simp [b, pow_add, Nat.mul_comm 4 x.size, pow_mul]; ring

theorem recoverCuts_fit (x : Instance) (w : PTime.Encoding.Bits) :
    (Answer.cuts (recoverCuts (x, w))).encodedLength ≤ x.cutoff :=
  prefixCuts_fit x (mesh x) (commands x w) (mesh_size x) (command_count x w).le

end TFNP.ConsensusHalving
