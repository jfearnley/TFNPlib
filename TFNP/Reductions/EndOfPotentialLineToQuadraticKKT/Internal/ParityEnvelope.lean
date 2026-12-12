import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaSampling
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.ProbeThresholds

/-!
# Combining the four parity sectors

At any point the envelope is at least one third and at most two
thirds. A sector with no nearby center is below that range. A sector
with a nearby center compares at those thresholds exactly as the
mesa variants at that center do.
-/

namespace TFNP.QuadraticKKT.Mesa

abbrev Parity := Bool × Bool

def addressedParity {n : Nat} (i : GridAddress n) : Parity :=
  ((i 0).val % 2 == 1, (i 1).val % 2 == 1)

noncomputable def sectorMaximum (values : Parity → Rat) : Rat :=
  Finset.univ.sup' Finset.univ_nonempty values

theorem sample_below_of_far (s : Sample) (mesh steepness : Rat) (x : Point)
    (positive : 0 < steepness) (scale : 12 ≤ steepness*mesh)
    (xRange : InBox x) (pRange : InBox s.location)
    (gradient : ∀ i, |s.gradient i| ≤ 1/100) (intercept : ∀ f, s.intercept f ≤ 3/5)
    (far : ¬distanceLE x s.location (3*mesh/4)) :
    s.value mesh steepness x ≤ 0 := by
  unfold distanceLE at far
  push Not at far
  obtain ⟨axis,away⟩ := far
  have radius : mesh/2+3/steepness ≤ 3*mesh/4 := by
    have h : 3/steepness ≤ mesh/4 :=
      (div_le_iff₀ positive).mpr (by linarith only [scale])
    linarith only [h]
  rcases le_total 0 (x axis-s.location axis) with upper | lower
  · exact s.value_le_zero_of_far mesh steepness x positive (distanceLE_unit xRange pRange)
      (fun i => (gradient i).trans (by norm_num)) (fun f => (intercept f).trans (by norm_num))
      axis true (by
        change mesh/2+3/steepness ≤ x axis-s.location axis
        rw [abs_of_nonneg upper] at away
        exact radius.trans away.le)
  · exact s.value_le_zero_of_far mesh steepness x positive (distanceLE_unit xRange pRange)
      (fun i => (gradient i).trans (by norm_num)) (fun f => (intercept f).trans (by norm_num))
      axis false (by
        rw [abs_of_nonpos lower] at away
        exact radius.trans away.le)

private theorem sample_at_most_two_thirds (s : Sample) (mesh steepness : Rat) (x : Point)
    (xRange : InBox x) (pRange : InBox s.location)
    (gradient : ∀ i, |s.gradient i| ≤ 1/100) (intercept : s.intercept .center ≤ 3/5) :
    s.value mesh steepness x ≤ 2/3 := by
  have dotBound := dot_abs_le s.gradient (fun i => x i-s.location i) (1/100) 1
    gradient (distanceLE_unit xRange pRange)
  apply (s.value_le_piece mesh steepness x .center).trans
  change dot s.gradient (fun i => x i-s.location i)+s.intercept .center ≤ _
  linarith only [(abs_le.mp dotBound).2,intercept]

theorem variantEnvelope_range {ι : Type} [Fintype ι] [Nonempty ι]
    (n : Nat) (positive : 0 < n) (gradient : GridAddress n → Point)
    (intercept : GridAddress n → ι → Face → Rat)
    (steepness : Rat) (steepnessPos : 0 ≤ steepness) (x : Point) (inside : InBox x)
    (regular : (sampleVariantGrid n gradient intercept).Regular (meshSize n)) :
    let value := (sampleVariantGrid n gradient intercept).envelope (meshSize n) steepness x
    1/3 ≤ value ∧ value ≤ 2/3 := by
  let grid := sampleVariantGrid n gradient intercept
  let mesh := meshSize n
  have numeral : (1 : Rat) ≤ n := by exact_mod_cast positive
  have meshSmall : mesh ≤ 1 := (div_le_iff₀ (by positivity : (0 : Rat) < n)).mpr (by simpa using numeral)
  obtain ⟨p,close⟩ := gridPoint_exists_near positive x inside
  obtain ⟨j⟩ := ‹Nonempty ι›
  let a := (p,j)
  have mem : a ∈ grid.cells := Finset.mem_univ _
  refine ⟨((grid.samples a).value_ge_of_close mesh steepness x steepnessPos close
    (regular.gradient a mem) (fun f => (regular.intercept a mem f).1) meshSmall).trans
      (grid.value_le_envelope mesh steepness x a mem),?_⟩
  apply Finset.sup'_le _ _
  intro i member
  exact sample_at_most_two_thirds (grid.samples i) mesh steepness x inside (regular.location i member)
    (regular.gradient i member) (regular.intercept i member .center).2

/-- The values of the parity circuits combine to the global envelope
of the mesa variants, including across decoding transitions. -/
theorem sectorMaximum_eq_envelope {ι : Type} [Fintype ι] [Nonempty ι]
    (n : Nat) (positive : 0 < n) (gradient : GridAddress n → Point)
    (intercept : GridAddress n → ι → Face → Rat)
    (steepness : Rat) (steepnessPos : 0 < steepness) (scale : 12 ≤ steepness*meshSize n)
    (x : Point) (inside : InBox x)
    (regular : (sampleVariantGrid n gradient intercept).Regular (meshSize n))
    (values : Parity → Rat)
    (farSector : ∀ c, (¬∃ i : GridAddress n, addressedParity i = c ∧
      distanceLE x (gridPoint i) (3*meshSize n/4)) → values c < 1/3)
    (nearSector : ∀ (i : GridAddress n), distanceLE x (gridPoint i) (3*meshSize n/4) →
      ∀ t : Rat, 1/3 ≤ t → t ≤ 2/3 →
        let grid := sampleVariantGrid n gradient intercept
        (values (addressedParity i) ≤ t ↔
          ∀ j : ι, (grid.samples (i,j)).value (meshSize n) steepness x ≤ t) ∧
        (t ≤ values (addressedParity i) ↔
          ∃ j : ι, t ≤ (grid.samples (i,j)).value (meshSize n) steepness x)) :
    sectorMaximum values = (sampleVariantGrid n gradient intercept).envelope (meshSize n) steepness x := by
  let grid := sampleVariantGrid n gradient intercept
  let mesh := meshSize n
  let target := grid.envelope mesh steepness x
  have ⟨lower,upper⟩ := variantEnvelope_range n positive gradient intercept steepness steepnessPos.le x inside regular
  change 1/3 ≤ target at lower
  change target ≤ 2/3 at upper
  apply le_antisymm
  · apply Finset.sup'_le _ _
    intro c _
    by_cases near : ∃ i : GridAddress n, addressedParity i = c ∧ distanceLE x (gridPoint i) (3*mesh/4)
    · obtain ⟨i,parity,close⟩ := near
      rw [← parity]
      exact (nearSector i close target lower upper).1.mpr
        (fun j => grid.value_le_envelope mesh steepness x (i,j) (Finset.mem_univ _))
    · exact (farSector c near).le.trans lower
  · obtain ⟨winner,inGrid,value⟩ := Finset.exists_mem_eq_sup' grid.nonempty
      (fun i => (grid.samples i).value mesh steepness x)
    have win : target = (grid.samples winner).value mesh steepness x := value
    have near : distanceLE x (gridPoint winner.1) (3*mesh/4) := by
      by_contra far
      have bound := sample_below_of_far (grid.samples winner) mesh steepness x steepnessPos scale inside
        (regular.location winner inGrid) (regular.gradient winner inGrid)
        (fun f => (regular.intercept winner inGrid f).2) far
      rw [win] at lower
      linarith only [bound,lower]
    have good := (nearSector winner.1 near target lower upper).2.mpr ⟨winner.2,win.le⟩
    exact good.trans (Finset.le_sup' values (Finset.mem_univ _))

end TFNP.QuadraticKKT.Mesa
