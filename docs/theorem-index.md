# Theorem index

Import `TFNP` for the full catalogue, or import an individual result file for a narrower dependency.

Trace the hardness and membership proofs from each class's defining problem in the [reduction maps](reduction-maps/README.md).

| Problem | Defining variant | Checked results |
| --- | --- | --- |
| Bimatrix | Exact Nash equilibrium in a two-player game with arbitrary rational payoffs | [PPAD-complete](../TFNP/Results/PPAD/Bimatrix/Completeness.lean), [reduction from ReBimatrix](../TFNP/Reductions/ReBimatrixToBimatrix.lean), [reduction to LinearFixpoint](../TFNP/Reductions/BimatrixToLinearFixpoint.lean), [Chen, Deng and Teng, Theorem 5.2](https://arxiv.org/abs/0704.1678) |
| BimatrixNash | Approximate Nash equilibrium in a rational two-player game at a nonnegative size-indexed tolerance | [in PPAD](../TFNP/Results/PPAD/BimatrixNash/Containment.lean), [reduction to Bimatrix](../TFNP/Reductions/BimatrixNashToBimatrix.lean) |
| Brouwer | Approximate fixed point or Lipschitz violation for a weighted nonlinear circuit on a binary mesh in the cube | [PPAD-complete](../TFNP/Results/PPAD/Brouwer/Completeness.lean), [reduction from LinearFixpoint](../TFNP/Reductions/LinearFixpointToBrouwer.lean) |
| BimatrixStageOne | Covered stage-one bimatrix games from Definition 6.1, at tolerance `1 / (192 · 17088² · m⁵)` for `m` actions per player | [PPAD-hard](../TFNP/Results/PPAD/BimatrixStageOne/Hardness.lean), [reduction from ReBimatrix](../TFNP/Reductions/ReBimatrixToStageOne.lean), [Batziou, Fearnley, Ghosh and Savani, §6.1](https://arxiv.org/html/2602.18380v2#S6.SS1) |
| CircuitFlip | Minimize the unsigned output of a Boolean circuit under single-bit flips | [PLS-complete](../TFNP/Results/PLS/CircuitFlip/Completeness.lean) |
| ConsensusHalving | Normalized rational step densities and at most one cut per agent, with positive rational additive tolerance supplied in the instance | [PPA-complete](../TFNP/Results/PPA/ConsensusHalving/Completeness.lean), [interval semantics](../TFNP/Problems/ConsensusHalving/Semantics.lean), [reduction to Tucker](../TFNP/Reductions/ConsensusHalvingToTucker.lean) |
| ConsensusHalvingAt | The same valuation and answer formats with the rational tolerance fixed in the problem | [PPA-complete for 0 < ε < 1/5](../TFNP/Results/PPA/ConsensusHalvingAt/Completeness.lean), [in PPA at every fixed tolerance](../TFNP/Results/PPA/ConsensusHalvingAt/Containment.lean) |
| ContinuousLocalOpt | Three-dimensional normalized rational circuits with checked multiplication weights and a polynomial cutoff on traces | [CLS-complete](../TFNP/Results/CLS/ContinuousLocalOpt/Completeness.lean), [EOPL-complete](../TFNP/Results/EOPL/ContinuousLocalOpt/Completeness.lean), [in PPAD](../TFNP/Results/PPAD/ContinuousLocalOpt/Containment.lean), [in PLS](../TFNP/Results/PLS/ContinuousLocalOpt/Containment.lean) |
| EitherSolution | Pair of instances with a tagged answer for either component | [Generates the intersection of the two classes](../TFNP/Problems/EitherSolution.lean) |
| EndOfLine | Successor and predecessor circuits with a designated zero source | [PPAD-complete](../TFNP/Results/PPAD/EndOfLine/Completeness.lean), [in PPP](../TFNP/Results/PPP/EndOfLine/Containment.lean), [in PPA](../TFNP/Results/PPA/EndOfLine/Containment.lean), [in PPADS](../TFNP/Results/PPADS/EndOfLine/Containment.lean) |
| EndOfPotentialLine | Unsigned potential with zero at the designated source. Accept a line inconsistency or a non-increasing consistent edge. | [EOPL-complete](../TFNP/Results/EOPL/EndOfPotentialLine/Completeness.lean), [CLS-complete](../TFNP/Results/CLS/EndOfPotentialLine/Completeness.lean), [in PPAD](../TFNP/Results/PPAD/EndOfPotentialLine/Containment.lean), [in PLS](../TFNP/Results/PLS/EndOfPotentialLine/Containment.lean) |
| Leaf | Two candidate neighbors per vertex with mutual adjacency | [PPA-complete](../TFNP/Results/PPA/Leaf/Completeness.lean), [PPAD-hard](../TFNP/Results/PPAD/Leaf/Hardness.lean) |
| KuhnSperner | A fully colored simplex in a Kuhn triangulation with a binary side length and a Boolean labeling circuit | [PPAD-complete](../TFNP/Results/PPAD/KuhnSperner/Completeness.lean), [reduction from Brouwer](../TFNP/Reductions/BrouwerToKuhnSperner.lean) |
| LocalOpt | Circuit next state and unsigned cost, with a non-decreasing move as an answer | [PLS-complete](../TFNP/Results/PLS/LocalOpt/Completeness.lean) |
| OPDC | Ordered-slice fixed point or a local violation on a succinct rectangular grid | [UEOPL-complete](../TFNP/Results/UEOPL/OPDC/Completeness.lean), [reduction from padded forward lines](../TFNP/Reductions/PaddedUniqueForwardEOPLToOPDC.lean), [reduction to unique forward lines](../TFNP/Reductions/OPDCToUniqueForwardEOPL.lean), [certified verifier](../TFNP/Problems/OPDC/Verifier.lean), [ordered-slice fixed points](../TFNP/Problems/OPDC/Slices.lean) |
| PaddedUniqueForwardEOPL | Active forward line with unit steps and a common last potential | [UEOPL-hard](../TFNP/Results/UEOPL/PaddedUniqueForwardEOPL/Hardness.lean), [padding reduction](../TFNP/Reductions/UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.lean) |
| Pigeon | Find a collision or a preimage of zero | [PPP-complete](../TFNP/Results/PPP/Pigeon/Completeness.lean), [PPAD-hard](../TFNP/Results/PPAD/Pigeon/Hardness.lean) |
| SinkOfDag | Strictly increasing potential edges with a distinguished zero start. Accept a stopped start or a witnessed sink. | [PLS-complete](../TFNP/Results/PLS/SinkOfDag/Completeness.lean) |
| SinkOfLine | EndOfLine circuits with a designated zero source and successor-then-predecessor violations | [PPADS-complete](../TFNP/Results/PPADS/SinkOfLine/Completeness.lean), [in PPP](../TFNP/Results/PPP/SinkOfLine/Containment.lean), [Ghentiyala and Li, Definition 2.9](https://eccc.weizmann.ac.il/report/2025/123/revision/1/download) |
| SinkOfDagOrEndOfLine | The concrete either-solution problem for the PLS and PPAD anchors | [in PPAD](../TFNP/Results/PPAD/SinkOfDagOrEndOfLine/Containment.lean), [in PLS](../TFNP/Results/PLS/SinkOfDagOrEndOfLine/Containment.lean), [generates PPAD ∩ PLS](../TFNP/Results/EitherSolution.lean), [EOPL-complete](../TFNP/Results/EOPL/SinkOfDagOrEndOfLine/Completeness.lean), [CLS-complete](../TFNP/Results/CLS/SinkOfDagOrEndOfLine/Completeness.lean) |
| UniqueEndOfPotentialLine | Inherited EndOfPotentialLine answers and pairs of active vertices with overlapping potentials | [UEOPL-complete](../TFNP/Results/UEOPL/UniqueEndOfPotentialLine/Completeness.lean), [in EOPL](../TFNP/Results/EOPL/UniqueEndOfPotentialLine/Containment.lean), [in CLS](../TFNP/Results/CLS/UniqueEndOfPotentialLine/Containment.lean), [in PPAD](../TFNP/Results/PPAD/UniqueEndOfPotentialLine/Containment.lean), [in PLS](../TFNP/Results/PLS/UniqueEndOfPotentialLine/Containment.lean) |
| LinearFixpoint | Exact rational fixed point with a checked evaluation trace | [PPAD-complete](../TFNP/Results/PPAD/LinearFixpoint/Completeness.lean) |
| PolymatrixWSNE | Normalized finite rational polymatrix game. Completeness holds for fixed rational additive 0 ≤ ε < 1/3 | [PPAD-complete](../TFNP/Results/PPAD/PolymatrixWSNE/Completeness.lean) |
| RestrictedPolymatrixWSNE | Two actions per player, bipartite, maximum degree three. Completeness holds for fixed rational additive 0 ≤ ε < 1/3 | [PPAD-complete](../TFNP/Results/PPAD/RestrictedPolymatrixWSNE/Completeness.lean) |
| PureCircuit | Robust three-valued gate constraints | [PPAD-complete](../TFNP/Results/PPAD/PureCircuit/Completeness.lean) |
| RestrictedPureCircuit | Restricted gate set and bipartite degree-three interaction graph | [PPAD-complete](../TFNP/Results/PPAD/RestrictedPureCircuit/Completeness.lean) |
| ReBimatrix | Square `{0,1,2,8}` bimatrix games with the row and column restrictions of Definition 5.2, at additive tolerance δ/(24m) for fixed δ below 1/2 | [PPAD-hard](../TFNP/Results/PPAD/ReBimatrix/Hardness.lean), [reduction from RePolymatrix](../TFNP/Reductions/RePolymatrixToReBimatrix.lean), [Batziou, Fearnley, Ghosh and Savani, Theorem 2](https://arxiv.org/abs/2602.18380v2) |
| RePolymatrix | Bipartite two-action polymatrix games with diagonal or antidiagonal {0,1,2} payoff matrices and directed in-degree and out-degree at most two | [PPAD-hard for ε < 1/2](../TFNP/Results/PPAD/RePolymatrix/Hardness.lean), [reduction from RestrictedPureCircuit](../TFNP/Reductions/RestrictedPureCircuitToRePolymatrix.lean), [Batziou, Fearnley, Ghosh and Savani, Theorem 1](https://arxiv.org/abs/2602.18380v2) |
| SparseWinLoseBimatrix | Approximate Nash equilibrium in a 3-sparse win–lose bimatrix game at a nonnegative size-indexed tolerance | [in PPAD](../TFNP/Results/PPAD/SparseWinLoseBimatrix/Containment.lean), [reduction to BimatrixNash](../TFNP/Reductions/SparseWinLoseBimatrixToBimatrixNash.lean) |
| SparseWinLoseBimatrixWSNE | Approximate well-supported equilibrium in a 3-sparse win–lose bimatrix game at a positive size-indexed tolerance | [in PPAD](../TFNP/Results/PPAD/SparseWinLoseBimatrixWSNE/Containment.lean), [reduction to sparse approximate Nash equilibrium](../TFNP/Reductions/SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix.lean) |
| StrongSperner | Sign coverage on a unary grid with inward boundary labels | [PPAD-complete](../TFNP/Results/PPAD/StrongSperner/Completeness.lean) |
| SuperUniqueTarski | Circuit fixed point or a monotonicity, slice non-uniqueness, or encoding violation on a succinct rectangular grid | [in UEOPL](../TFNP/Results/UEOPL/SuperUniqueTarski/Containment.lean), [reduction to OPDC](../TFNP/Reductions/SuperUniqueTarskiToOPDC.lean), [Fearnley and Savani, Definition 6 and Theorem 10](https://arxiv.org/abs/2411.05666v3) |
| Tucker | Adjacent opposite labels or a boundary antipodality violation on a succinct rectangular grid | [PPA-complete](../TFNP/Results/PPA/Tucker/Completeness.lean), [reduction to Leaf](../TFNP/Reductions/TuckerToLeaf.lean) |
| TwoDimensionalTucker | The square-grid variant of Tucker | [PPA-complete](../TFNP/Results/PPA/TwoDimensionalTucker/Completeness.lean), [reduction from Leaf](../TFNP/Reductions/LeafToTwoDimensionalTucker.lean), [reduction to Tucker](../TFNP/Reductions/TwoDimensionalTuckerToTucker.lean), [reduction to two-dimensional Strong Tucker](../TFNP/Reductions/TwoDimensionalTuckerToTwoDimensionalStrongTucker.lean) |
| StrongTucker | Nearby points with both signs represented in every label coordinate | [Certified verifier](../TFNP/Problems/Tucker/Verifier.lean), [sign-cluster selection](../TFNP/Problems/Tucker/SignCluster.lean), [antipodal fold lemma](../TFNP/Reductions/TwoDimensionalStrongTuckerToNDStrongTucker/SnakeSymmetry.lean) |
| TwoDimensionalStrongTucker | Sign coverage on a square grid with two-bit labels | [PPA-complete](../TFNP/Results/PPA/TwoDimensionalStrongTucker/Completeness.lean), [reduction to two-dimensional Tucker](../TFNP/Reductions/TwoDimensionalStrongTuckerToTwoDimensionalTucker.lean) |
| NDStrongTucker | Strong Tucker on at least two axes with eight positions per axis | [PPA-complete](../TFNP/Results/PPA/NDStrongTucker/Completeness.lean), [reduction from two-dimensional Strong Tucker](../TFNP/Reductions/TwoDimensionalStrongTuckerToNDStrongTucker.lean), [reduction to fixed-tolerance Consensus Halving](../TFNP/Reductions/NDStrongTuckerToConsensusHalvingAt.lean) |
| UniqueForwardEOPL | Successor and potential circuits, with a line end, bad potential step, or overlapping potentials as an answer | [UEOPL-complete](../TFNP/Results/UEOPL/UniqueForwardEOPL/Completeness.lean), [unit-increment subdivision](../TFNP/Reductions/UniqueForwardEOPLToUniqueForwardEOPLPlusOne.lean) |
| UniqueForwardEOPLPlusOne | Unit-increment forward line with equal-potential witnesses | [UEOPL-complete](../TFNP/Results/UEOPL/UniqueForwardEOPLPlusOne/Completeness.lean), [reversible pebbling reduction](../TFNP/Reductions/UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.lean) |

## Class containments

- [`ppad_subset_ppads`](../TFNP/Results/PPADS/EndOfLine/Containment.lean#L12) uses the [identity instance and answer maps for the reduction to SinkOfLine](../TFNP/Reductions/EndOfLineToSinkOfLine.lean).
- `ueopl_subset_eopl` uses the [identity instance map and inherited answer constructor](../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean).
- `eopl_subset_ppad` projects the [underlying EndOfLine instance](../TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean).
- `cls_subset_ppad` uses the [certified oriented Kuhn-grid reduction](../TFNP/Reductions/ContinuousLocalOptToEndOfLine.lean).
- `cls_subset_pls` uses the [certified rounded local search reduction](../TFNP/Reductions/ContinuousLocalOptToLocalOpt.lean).
- `cls_subset_ppad_inter_pls` combines those two reductions. [Class containment theorems](../TFNP/Results/Containments.lean)
- `eopl_subset_pls` uses the [reduction to complemented local cost](../TFNP/Reductions/EndOfPotentialLineToLocalOpt.lean).
- `ppad_inter_pls_subset_eopl` uses the [certified ranked-network reduction](../TFNP/Reductions/SinkOfDagOrEndOfLineToEndOfPotentialLine.lean).
- `eopl_eq_inter` proves EOPL = PPAD ∩ PLS, and `cls_subset_eopl` follows from the two outgoing CLS reductions. [Class containment theorems](../TFNP/Results/Containments.lean)
- `eopl_subset_cls` uses the [certified continuous staircase reduction](../TFNP/Reductions/EndOfPotentialLineToContinuousLocalOpt.lean).
- `eopl_eq_cls`, `cls_eq_ppad_inter_pls`, and `ueopl_subset_cls` combine these inclusions. [Class equalities](../TFNP/Results/Collapse.lean)
- `ueopl_subset_ppad` composes the two inclusions. [Class containment theorems](../TFNP/Results/Containments.lean)
- [`ppads_subset_ppp`](../TFNP/Results/PPP/SinkOfLine/Containment.lean#L12) uses the [SinkOfLine-to-Pigeon reduction](../TFNP/Reductions/SinkOfLineToPigeon.lean).
- `ppad_subset_ppp` uses [EndOfLine in PPP via SinkOfLine](../TFNP/Results/PPP/EndOfLine/Containment.lean).
- `ppad_subset_ppa` uses the [EndOfLine-to-Leaf reduction](../TFNP/Reductions/EndOfLineToLeaf.lean).

The [class-collapse criteria](../TFNP/Results/Collapse.lean) identify the exact reductions for the equalities with PPAD ∩ PLS.

## The PPAD-completeness route for additive polymatrix WSNE

The hardness direction follows EndOfLine → StrongSperner → PureCircuit → RestrictedPureCircuit → RestrictedPolymatrixWSNE → PolymatrixWSNE. Membership follows PolymatrixWSNE → LinearFixpoint → Brouwer → KuhnSperner → EndOfLine and holds at every fixed nonnegative rational tolerance. The strict threshold and the two-action, bipartite, degree-three restriction come from Deligkas, Fearnley, Hollender and Melissourgos, Theorem 4.3. [Pure-Circuit: Tight Inapproximability for PPAD](https://doi.org/10.1145/3678166) · [Restricted completeness](../TFNP/Results/PPAD/RestrictedPolymatrixWSNE/Completeness.lean) · [General completeness](../TFNP/Results/PPAD/PolymatrixWSNE/Completeness.lean)

The [PPAD reduction map](reduction-maps/PPAD.md) links the checked reduction for each step.

## The PPA-completeness route for approximate Consensus Halving

The hardness route starts at Leaf, passes through two-dimensional Tucker, two-dimensional Strong Tucker, and ND-Strong Tucker, and reaches Consensus Halving at fixed tolerance `0 < ε < 1/5`. The fold reduces each square axis to eight positions and retains the sign information needed for answer recovery. The next reduction uses the cut budget to recover either a sign-covering cluster or a boundary violation. Allowing the tolerance as part of the instance gives general hardness by choosing `ε = 1/10`. Membership reduces to Tucker and then to Leaf. [Two-dimensional Tucker hardness](../TFNP/Results/PPA/TwoDimensionalTucker/Hardness.lean) · [Fixed-tolerance completeness](../TFNP/Results/PPA/ConsensusHalvingAt/Completeness.lean) · [Deligkas et al., §§4–5](https://arxiv.org/pdf/2201.10011)

## Continuous local optimization

The problem accepts an approximate local optimum or a Lipschitz violation. It checks exact evaluation traces and bounds their encoded length. The finite-grid totality proof produces a witness within that bound. [Problem definition](../TFNP/Problems/ContinuousLocalOpt.lean) · [Answer semantics](../TFNP/Problems/ContinuousLocalOpt/AnswerSemantics.lean) · [Bounded totality](../TFNP/Problems/ContinuousLocalOpt/BoundedTotality.lean)

The outgoing reductions use an oriented Kuhn grid for PPAD and rounded local search for PLS. The incoming reduction from EndOfPotentialLine uses a continuous staircase. [CLS reduction map](reduction-maps/CLS.md) · [PPAD containment](../TFNP/Results/PPAD/ContinuousLocalOpt/Containment.lean) · [PLS containment](../TFNP/Results/PLS/ContinuousLocalOpt/Containment.lean)

The [contributor example](contributor-example.md) follows one reduction from its maps to the class inclusion. The problem and reduction modules give literature references and specify how they treat malformed inputs. The [design guide](design.md) explains the typed search problems, reductions, and class definitions.
