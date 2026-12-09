import TFNP.Reductions.LeafToTwoDimensionalTucker.Synthesis

/-!
# Leaf reduces to two-dimensional Tucker

The graph's incident edges are drawn as directed wires in a square grid.
The labeling circuit evaluates the tile containing a query point by
looking up its row and column routes. The boundary tiles enforce
antipodality. Complementary neighbors recover a vertex of degree at most
one other than the designated leaf.

## References

Aisenberg, Bonet and Buss, [2-D Tucker is PPA complete](https://mathweb.ucsd.edu/~sbuss/ResearchWeb/TuckerPPA/paper.pdf),
Section 3.
-/

namespace TFNP.LeafToTwoDimensionalTucker

noncomputable def reduction : Reduction Leaf.problem (Tucker.problem .square) :=
  Reduction.ofCompiled buildSquare recover ⟨buildSquareCertificate⟩
    recoveryFrame ⟨leafFromTucker_tm_certificate⟩ correct

end TFNP.LeafToTwoDimensionalTucker
