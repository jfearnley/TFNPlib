import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaProbeSelection
import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.GatePenalty

/-!
# Comparing clamped and unclamped probes

The circuit keeps each probe in the unit interval before taking
its median. For thresholds strictly inside that interval, it can
still be compared to the original mesa values after accounting for
the additive offsets from the comparator network.
-/

namespace TFNP.QuadraticKKT.Mesa

open Backpropagation

abbrev ProbeTriple := {t : Finset Probe // t ∈ probeTriples}

noncomputable def probeMedian (values : Probe → Rat) (offset : ProbeTriple → Probe → Rat) : Rat :=
  probeTriples.attach.sup' (probeTriples_nonempty.attach)
    (fun t => t.val.inf' (probeTriple_nonempty t.val t.property) (fun j => values j+offset t j))

theorem probeMedian_le {values : Probe → Rat} {offset : ProbeTriple → Probe → Rat} {t : Rat}
    (bound : ∀ a : ProbeTriple, ∃ j ∈ a.val, values j+offset a j ≤ t) :
    probeMedian values offset ≤ t := by
  apply Finset.sup'_le _ _
  intro a _
  obtain ⟨j,member,le⟩ := bound a
  exact (Finset.inf'_le _ member).trans le

theorem le_probeMedian {values : Probe → Rat} {offset : ProbeTriple → Probe → Rat} {t : Rat}
    (a : ProbeTriple) (bound : ∀ j ∈ a.val, t ≤ values j+offset a j) :
    t ≤ probeMedian values offset := by
  have lower : t ≤ a.val.inf' (probeTriple_nonempty a.val a.property) (fun j => values j+offset a j) :=
    Finset.le_inf' _ _ bound
  exact lower.trans (Finset.le_sup' (fun t : ProbeTriple =>
    t.val.inf' (probeTriple_nonempty t.val t.property) (fun j => values j+offset t j)) (Finset.mem_attach _ a))

theorem probeMedian_le_badThreshold (values : Probe → Rat) (offset : ProbeTriple → Probe → Rat)
    (maximum budget : Rat) (good : Finset Probe) (count : 3 ≤ good.card)
    (reliable : ∀ j ∈ good, values j ≤ maximum) (bounded : ∀ a : ProbeTriple, ∀ j ∈ a.val, offset a j ≤ budget) :
    probeMedian values offset ≤ maximum+budget := by
  apply probeMedian_le
  intro a
  obtain ⟨j,jMem,jGood⟩ := probeTriple_hits a.val a.property good count
  exact ⟨j,jMem,add_le_add (reliable j jGood) (bounded a j jMem)⟩

private theorem clip_threshold (a offs threshold : Rat)
    (above : offs < threshold) (below : threshold < 1+offs) :
    (clip a+offs ≤ threshold ↔ a+offs ≤ threshold) ∧
      (threshold ≤ clip a+offs ↔ threshold ≤ a+offs) := by
  rcases le_total a 0 with low | nonneg
  · have clips : clip a = 0 := max_eq_left ((min_le_right 1 a).trans low)
    rw [clips,zero_add]
    have low' : a+offs < threshold := by linarith only [low,above]
    simp [above.le,low'.le,not_le_of_gt above,not_le_of_gt low']
  rcases le_total a 1 with within | high
  · have clips : clip a = a := by rw [clip,min_eq_right within,max_eq_right nonneg]
    simp [clips]
  · have clips : clip a = 1 := by rw [clip,min_eq_left high,max_eq_right zero_le_one]
    rw [clips]
    have high' : threshold < a+offs := by linarith only [high,below]
    simp [below.le,high'.le,not_le_of_gt below,not_le_of_gt high']

theorem clampedProbeMedian_threshold (values : Probe → Rat) (offset : ProbeTriple → Probe → Rat)
    (budget threshold : Rat) (above : budget < threshold) (below : threshold < 1-budget)
    (bounded : ∀ a : ProbeTriple, ∀ j ∈ a.val, |offset a j| ≤ budget) :
    let clamped := probeMedian (fun j => clip (values j)) offset
    let ideal := probeMedian values offset
    (clamped ≤ threshold ↔ ideal ≤ threshold) ∧ (threshold ≤ clamped ↔ threshold ≤ ideal) := by
  have point (a : ProbeTriple) (j : Probe) (member : j ∈ a.val) :=
    clip_threshold (values j) (offset a j) threshold
      (by linarith only [(abs_le.mp (bounded a j member)).2,above])
      (by linarith only [(abs_le.mp (bounded a j member)).1,below])
  dsimp only [probeMedian]
  constructor
  · simp only [Finset.sup'_le_iff,Finset.inf'_le_iff]
    constructor <;> intro h a member <;> obtain ⟨j,jMem,bound⟩ := h a member
    · exact ⟨j,jMem,(point a j jMem).1.mp bound⟩
    · exact ⟨j,jMem,(point a j jMem).1.mpr bound⟩
  · simp only [Finset.le_sup'_iff,Finset.le_inf'_iff]
    constructor <;> rintro ⟨a,member,bound⟩
    · exact ⟨a,member,fun j jMem => (point a j jMem).2.mp (bound j jMem)⟩
    · exact ⟨a,member,fun j jMem => (point a j jMem).2.mpr (bound j jMem)⟩

theorem probeMedian_merge (base : Sample) (intercepts : Probe → Face → Rat)
    (offset : ProbeTriple → Probe → Rat) (mesh steepness : Rat) (x : Point) :
    probeMedian (fun j => ({base with intercept := intercepts j} : Sample).value mesh steepness x) offset =
      probeTriples.attach.sup' probeTriples_nonempty.attach
        (fun a => (mergeProbeSample base intercepts (offset a) a.val
          (probeTriple_nonempty a.val a.property)).value mesh steepness x) := by
  simp only [probeMedian,mergeProbeSample_value]

end TFNP.QuadraticKKT.Mesa
