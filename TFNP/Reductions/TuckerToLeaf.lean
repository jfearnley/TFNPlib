import TFNP.Reductions.TuckerToLeaf.FullBoundaryCofaces
import TFNP.Reductions.TuckerToLeaf.GapCofaces
import TFNP.Reductions.TuckerToLeaf.LocalDegree
import TFNP.Reductions.TuckerToLeaf.UnitRiseCofaces

/-!
# Tucker reduces to Leaf

The construction follows the alternating-simplex parity graph of Prescott and Su,
[A constructive proof of Ky Fan's generalization of Tucker's lemma](https://doi.org/10.1016/j.jcta.2004.12.005).
The graph is represented by polynomial-time circuits for the two neighbor slots.
-/

namespace TFNP.Tucker

theorem cofaceCounts (bounds : List Nat) : CofaceCounts bounds where
  sameCarrier face good codim := by
    by_cases full : (face.getLastD []).sum = (face.headD []).sum + (faceCarrier bounds face).1
    · exact sameCarrier_cofaces_length_of_full_rise good codim full
    · have lower := rank_span_ge_dimension face (faceValid_ordered _ _ good)
      have upper := faceValid_rank_budget _ _ good
      change (face.headD []).sum + faceDimension face ≤ (face.getLastD []).sum at lower
      have rise : (face.getLastD []).sum = (face.headD []).sum + faceDimension face := by omega
      by_cases wall : (faceCarrier bounds face).1 < bounds.length
      · exact boundary_unitRise_cofaces_length good codim rise (Prod.ext rfl rfl) wall
      · have bound := faceCarrier_dimension_le _ _ good
        exact box_unitRise_cofaces_length good codim rise (faceCarrier_top good (by omega))
  nextHemisphere _ good full next sign := nextHemisphere_cofaces_length good full next sign
  box _ good full top := box_cofaces_length good full top

noncomputable def toLeaf : Reduction (problem .grid) Leaf.problem :=
  toLeafOfCofaceCounts fun x _ => cofaceCounts x.bounds

end TFNP.Tucker
