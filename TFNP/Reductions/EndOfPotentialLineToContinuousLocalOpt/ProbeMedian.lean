module

public import TFNP.Reductions.EndOfPotentialLineToContinuousLocalOpt.GridProbes
public import Mathlib.Data.Finset.Lattice.Fold
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Data.Fintype.Card
public import Mathlib.Data.Fintype.Fin

/-! # Majority selection for the five arithmetic probes -/

namespace TFNP.MeteredSubdivision

public section

theorem goodProbes_count (x y : ℚ) (hx : x < 1) (hy : y < 1) :
    ∃ safe : Finset (Fin 5), 3 ≤ safe.card ∧ ∀ i ∈ safe, probeSafe x i ∧ probeSafe y i := by
  classical
  let misses (f : ℚ) : Finset (Fin 5) := Finset.univ.filter (fun i => ¬probeSafe f i)
  have one (f : ℚ) (bound : f < 1) : (misses f).card ≤ 1 := by
    apply Finset.card_le_one.mpr
    intro i hi j hj
    exact unsafeProbe_unique f bound i j (Finset.mem_filter.mp hi).2 (Finset.mem_filter.mp hj).2
  let bad := misses x ∪ misses y
  have count : bad.card ≤ 2 := (Finset.card_union_le _ _).trans (Nat.add_le_add (one x hx) (one y hy))
  let good := Finset.univ \ bad
  have size : good.card = 5 - bad.card := by
    change (Finset.univ \ bad).card = _
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ bad)]
    simp
  refine ⟨good,by omega,?_⟩
  intro i goodProbe
  have clear : i ∉ bad := (Finset.mem_sdiff.mp goodProbe).2
  constructor
  · by_contra missed
    exact clear (Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,missed⟩))
  · by_contra missed
    exact clear (Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,missed⟩))

private def probeTriples : Finset (Finset (Fin 5)) := (Finset.univ : Finset (Fin 5)).powersetCard 3

private theorem probeTriples_nonempty : probeTriples.Nonempty := by
  apply Finset.powersetCard_nonempty.mpr
  decide

private def tripleLower (values : Fin 5 → ℚ) (s : {s // s ∈ probeTriples}) : ℚ :=
  s.val.inf' (Finset.card_pos.mp (by rw [(Finset.mem_powersetCard.mp s.property).2]; decide)) values

/-- The median uses only minimum and maximum, so it can be implemented by
a fixed arithmetic circuit. -/
def probeMedian (values : Fin 5 → ℚ) : ℚ :=
  probeTriples.attach.sup' probeTriples_nonempty.attach (tripleLower values)

theorem probeMedian_eq (values : Fin 5 → ℚ) (value : ℚ) (good : Finset (Fin 5))
    (majority : 3 ≤ good.card) (sound : ∀ i ∈ good, values i = value) : probeMedian values = value := by
  unfold probeMedian
  apply le_antisymm
  · apply Finset.sup'_le
    intro triple _
    have three := (Finset.mem_powersetCard.mp triple.property).2
    have union : (triple.val ∪ good).card ≤ 5 := by
      simpa using Finset.card_le_card (Finset.subset_univ (triple.val ∪ good))
    have count := Finset.card_inter_add_card_union triple.val good
    obtain ⟨i,member⟩ : (triple.val ∩ good).Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨present,right⟩ := Finset.mem_inter.mp member
    rw [← sound i right]
    exact Finset.inf'_le values present
  · obtain ⟨triple,within,three⟩ := Finset.exists_subset_card_eq majority
    have included : triple ∈ probeTriples := Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,three⟩
    let t : {s // s ∈ probeTriples} := ⟨triple,included⟩
    have lower : value ≤ tripleLower values t := by
      apply Finset.le_inf'
      intro i hi
      exact (sound i (within hi)).ge
    exact lower.trans (Finset.le_sup' (s := probeTriples.attach) (f := tripleLower values) (Finset.mem_attach _ t))

theorem probeMedian_recovers (x y : ℚ) (hx : x < 1) (hy : y < 1) (values : Fin 5 → ℚ) (answer : ℚ)
    (sound : ∀ i, probeSafe x i → probeSafe y i → values i = answer) : probeMedian values = answer := by
  obtain ⟨good,majority,valid⟩ := goodProbes_count x y hx hy
  exact probeMedian_eq values answer good majority (fun i hi => sound i (valid i hi).1 (valid i hi).2)

theorem probeValues_count (values : Fin 5 → ℚ) (value : ℚ) (good : Finset (Fin 5))
    (majority : 3 ≤ good.card) (sound : ∀ i ∈ good, values i = value) :
    3 ≤ (List.ofFn values).count value := by
  rw [List.count_ofFn]
  exact majority.trans (Finset.card_le_card fun i hi =>
    Finset.mem_filter.mpr ⟨Finset.mem_univ _,sound i hi⟩)

end

end TFNP.MeteredSubdivision
