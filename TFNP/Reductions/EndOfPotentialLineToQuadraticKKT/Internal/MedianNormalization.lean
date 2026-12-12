import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeThresholds

/-! # Remove the common buffering transformation from a probe median -/

namespace TFNP.QuadraticKKT.Mesa

private theorem inf'_monotone_map {α : Type} (s : Finset α) (nonempty : s.Nonempty)
    (a : α → Rat) (f : Rat → Rat) (monotone : Monotone f) :
    f (s.inf' nonempty a) = s.inf' nonempty (fun i => f (a i)) := by
  apply le_antisymm
  · exact Finset.le_inf' _ _ (fun i mem => monotone (Finset.inf'_le _ mem))
  · obtain ⟨i,mem,eq⟩ := Finset.exists_mem_eq_inf' nonempty a
    rw [eq]
    exact Finset.inf'_le _ mem

private theorem sup'_monotone_map {α : Type} (s : Finset α) (nonempty : s.Nonempty)
    (a : α → Rat) (f : Rat → Rat) (monotone : Monotone f) :
    f (s.sup' nonempty a) = s.sup' nonempty (fun i => f (a i)) := by
  apply le_antisymm
  · obtain ⟨i,mem,eq⟩ := Finset.exists_mem_eq_sup' nonempty a
    rw [eq]
    exact Finset.le_sup' (fun i => f (a i)) mem
  · exact Finset.sup'_le _ _ (fun i mem => monotone (Finset.le_sup' _ mem))

theorem probeMedian_monotone_map (a b : Probe → Rat)
    (offset offset' : ProbeTriple → Probe → Rat) (f : Rat → Rat) (monotone : Monotone f)
    (mapLeaf : ∀ t : ProbeTriple, ∀ j ∈ t.val, f (a j+offset t j) = b j+offset' t j) :
    f (probeMedian a offset) = probeMedian b offset' := by
  unfold probeMedian
  rw [sup'_monotone_map _ _ _ _ monotone]
  apply Finset.sup'_congr probeTriples_nonempty.attach rfl
  intro t _
  rw [inf'_monotone_map _ _ _ _ monotone]
  exact Finset.inf'_congr (probeTriple_nonempty t.val t.property) rfl (mapLeaf t)

theorem unbuffer_probeMedian (raw buffer : Probe → Rat) (adjustment : ProbeTriple → Probe → Rat)
    (shift : Rat) :
    2*probeMedian (fun j => 1/4+raw j/2+buffer j) adjustment-1/2+shift =
      probeMedian raw (fun t j => 2*(buffer j+adjustment t j)+shift) :=
  probeMedian_monotone_map _ _ _ _ (fun q => 2*q-1/2+shift)
    (by intro a b le; dsimp only; linarith only [le]) (by intros; ring)

theorem probeMedian_bounded (a : Probe → Rat) (offset : ProbeTriple → Probe → Rat)
    (lo hi budget : Rat) (range : ∀ p, lo ≤ a p ∧ a p ≤ hi)
    (bounds : ∀ t : ProbeTriple, ∀ j ∈ t.val, |offset t j| ≤ budget) :
    lo-budget ≤ probeMedian a offset ∧ probeMedian a offset ≤ hi+budget := by
  obtain ⟨t,member⟩ := probeTriples_nonempty
  refine ⟨le_probeMedian ⟨t,member⟩ ?_,probeMedian_le ?_⟩
  · intro j mem
    linarith only [(range j).1,(abs_le.mp (bounds ⟨t,member⟩ j mem)).1]
  · intro t
    obtain ⟨j,mem⟩ := probeTriple_nonempty t.val t.property
    exact ⟨j,mem,by linarith only [(range j).2,(abs_le.mp (bounds t j mem)).2]⟩

end TFNP.QuadraticKKT.Mesa
