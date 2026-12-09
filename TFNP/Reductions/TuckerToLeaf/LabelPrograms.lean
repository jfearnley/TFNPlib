import TFNP.Reductions.TuckerToLeaf.NormalizedLabels

/-! # PTime programs for Tucker’s refined labels and witness recovery -/

namespace TFNP.Tucker

ptime_encoding normalizedLabelEncoding : Instance × RefinedPoint
ptime_encoding normalizedPairEncoding : Instance × RefinedPoint × RefinedPoint

ptime_compile normalizedLabel as normalizedLabel
ptime_compile recoverComplement as recoverComplement

end TFNP.Tucker
