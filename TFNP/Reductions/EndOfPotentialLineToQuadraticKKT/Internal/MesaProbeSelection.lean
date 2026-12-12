import TFNP.Reductions.EndOfPotentialLineToQuadraticKKT.Internal.MesaGrid
import Mathlib.Data.Finset.Powerset

/-!
# Selecting reliable probes with a median

Use the maximum of the ten triple minima. If at least three probes
have low values, every triple has a low member. If all five decode
the same center, each triple minimum can be written as a mesa at
that center by taking the minimum intercept separately for each face.
This representation allows independent perturbations of the probes
and of the comparator gates.
-/

namespace TFNP.QuadraticKKT.Mesa

abbrev Probe := Fin 5

def probeTriples : Finset (Finset Probe) := (Finset.univ : Finset Probe).powersetCard 3

theorem probeTriple_card (t : Finset Probe) (mem : t ∈ probeTriples) : t.card = 3 :=
  (Finset.mem_powersetCard.mp mem).2

theorem probeTriple_nonempty (t : Finset Probe) (mem : t ∈ probeTriples) : t.Nonempty :=
  Finset.card_pos.mp (by rw [probeTriple_card t mem]; decide)

theorem probeTriples_nonempty : probeTriples.Nonempty := by
  refine ⟨{0,1,2},?_⟩
  exact Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,by decide⟩

theorem probeTriple_hits (t : Finset Probe) (mem : t ∈ probeTriples)
    (reliable : Finset Probe) (count : 3 ≤ reliable.card) :
    ∃ j ∈ t, j ∈ reliable := by
  by_contra! disjoint
  have apart := Finset.disjoint_left.mpr disjoint
  have room := Finset.card_le_card (Finset.subset_univ (t ∪ reliable))
  rw [Finset.card_union_of_disjoint apart,probeTriple_card t mem,Finset.card_univ,Fintype.card_fin] at room
  omega

noncomputable def mergeProbeSample (base : Sample) (intercepts : Probe → Face → Rat)
    (offset : Probe → Rat) (t : Finset Probe) (nonempty : t.Nonempty) : Sample :=
  {base with intercept := fun face => t.inf' nonempty fun j => intercepts j face+offset j}

theorem mergeProbeSample_value (base : Sample) (intercepts : Probe → Face → Rat)
    (offset : Probe → Rat) (t : Finset Probe) (nonempty : t.Nonempty)
    (mesh steepness : Rat) (x : Point) :
    (mergeProbeSample base intercepts offset t nonempty).value mesh steepness x =
      t.inf' nonempty (fun j =>
        ({base with intercept := intercepts j} : Sample).value mesh steepness x+offset j) := by
  let merged := mergeProbeSample base intercepts offset t nonempty
  let probe := fun j => ({base with intercept := intercepts j} : Sample)
  have bound (face : Face) (j : Probe) (mem : j ∈ t) :
      merged.piece mesh steepness x face ≤ (probe j).piece mesh steepness x face+offset j := by
    have intercept := Finset.inf'_le (fun k => intercepts k face+offset k) mem
    cases face <;>
      simp only [merged,mergeProbeSample,probe,Sample.piece,Sample.plane] at intercept ⊢ <;>
      linarith only [intercept]
  apply le_antisymm
  · apply Finset.le_inf' _ _
    intro j mem
    obtain ⟨face,_,picked⟩ := Finset.exists_mem_eq_inf' (s := (Finset.univ : Finset Face))
      ⟨Face.center,Finset.mem_univ _⟩ ((probe j).piece mesh steepness x)
    have valueEq : (probe j).value mesh steepness x = (probe j).piece mesh steepness x face := picked
    rw [valueEq]
    exact (merged.value_le_piece mesh steepness x face).trans (bound face j mem)
  · apply merged.le_value
    intro face
    obtain ⟨j,mem,picked⟩ := Finset.exists_mem_eq_inf' nonempty (fun k => intercepts k face+offset k)
    have pieceEq : merged.piece mesh steepness x face = (probe j).piece mesh steepness x face+offset j := by
      cases face <;>
        simp only [merged,mergeProbeSample,probe,Sample.piece,Sample.plane,picked] <;> ring
    rw [pieceEq]
    exact (Finset.inf'_le _ mem).trans (add_le_add_left ((probe j).value_le_piece mesh steepness x face) _)

theorem mergeProbeSample_intercept_bound (base : Sample) (intercepts : Probe → Face → Rat)
    (offset : Probe → Rat) (t : Finset Probe) (nonempty : t.Nonempty)
    (reference : Rat) (pieceBudget compareBudget : Rat)
    (pieceBound : ∀ j ∈ t, ∀ face, |intercepts j face-reference| ≤ pieceBudget)
    (compareBound : ∀ j ∈ t, |offset j| ≤ compareBudget) (face : Face) :
    |(mergeProbeSample base intercepts offset t nonempty).intercept face-reference| ≤
      pieceBudget+compareBudget := by
  obtain ⟨j,mem,value⟩ := Finset.exists_mem_eq_inf' nonempty (fun k => intercepts k face+offset k)
  change |t.inf' nonempty (fun k => intercepts k face+offset k)-reference| ≤ _
  rw [value,show intercepts j face+offset j-reference = (intercepts j face-reference)+offset j by ring]
  exact (abs_add_le ..).trans (add_le_add (pieceBound j mem face) (compareBound j mem))

theorem perturbedTriple_le_badThreshold (values offsets : Probe → Rat) (badThreshold budget : Rat)
    (t : Finset Probe) (mem : t ∈ probeTriples) (good : Finset Probe) (count : 3 ≤ good.card)
    (reliable : ∀ j ∈ good, values j ≤ badThreshold) (offsetBound : ∀ j ∈ t, offsets j ≤ budget) :
    t.inf' (probeTriple_nonempty t mem) (fun j => values j+offsets j) ≤ badThreshold+budget := by
  obtain ⟨j,jMem,correct⟩ := probeTriple_hits t mem good count
  exact (Finset.inf'_le _ jMem).trans (add_le_add (reliable j correct) (offsetBound j jMem))

end TFNP.QuadraticKKT.Mesa
