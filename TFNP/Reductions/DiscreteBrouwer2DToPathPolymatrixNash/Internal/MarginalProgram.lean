import TFNP.Reductions.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Pairing

/-! # Compute the first component of a path player's joint strategy -/

namespace TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar

open Polymatrix

def spineRaw (input : Profile × Nat × Nat) : Rational :=
  let (p, group, action) := input
  sumRaw ((List.range 20).map fun b => p.prob group (b + 20 * action))

theorem spineRaw_spec (links : Data) (p : Profile) (mixed : checkMixedProfile (join links) p = true)
    (group : Nat) (action : Action) :
    0 < (spineRaw (p, group, action.val)).denominator ∧
      (spineRaw (p, group, action.val)).toRat = spine p group action := by
  have probabilities := checkMixedProfile_probabilities (join links) p mixed
  have positive (b : Nat) : 0 < (p.prob group b).denominator :=
    (probabilityAt_unit (p.row group) (probabilities group) b).1
  have spec := sumRaw_spec ((List.range 20).map fun b => p.prob group (b + 20 * action.val))
    (by
      intro q h
      obtain ⟨b, _, rfl⟩ := List.mem_map.mp h
      exact positive _)
  refine ⟨spec.1, ?_⟩
  rw [spineRaw, spec.2, List.map_map, sum_range_eq_sum_fin]
  unfold spine firstMarginal distribution
  rfl

ptime_compile spineRaw

end TFNP.DiscreteBrouwer2DToPathPolymatrixNash.Internal.Caterpillar
