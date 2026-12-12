# PPAD reduction map

The defining problem for PPAD is **EndOfLine**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/PPAD.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/PPAD/EndOfLine/Hardness.lean#L10">EndOfLine</a>
├── <a href="../../TFNP/Results/PPAD/StrongSperner/Hardness.lean#L8">StrongSperner</a> · <a href="../../TFNP/Reductions/EndOfLineToStrongSperner.lean#L30">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/PureCircuit/Hardness.lean#L8">PureCircuit</a> · <a href="../../TFNP/Reductions/StrongSpernerToPureCircuit.lean#L306">reduction</a>
│       └── <a href="../../TFNP/Results/PPAD/RestrictedPureCircuit/Hardness.lean#L8">RestrictedPureCircuit</a> · <a href="../../TFNP/Reductions/PureCircuitToRestrictedPureCircuit.lean#L75">reduction</a>
│           ├── <a href="../../TFNP/Results/PPAD/GraphicalGameNash/Hardness.lean">GraphicalGameNash</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToGraphicalGame.lean">reduction</a> (ε &lt; 1/2)
│           ├── <a href="../../TFNP/Results/PPAD/GraphicalGameWSNE/Hardness.lean">GraphicalGameWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToGraphicalGame.lean">reduction</a> (ε &lt; 1)
│           ├── <a href="../../TFNP/Results/PPAD/RestrictedPolymatrixWSNE/Hardness.lean#L19">RestrictedPolymatrixWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToRestrictedPolymatrixWSNE.lean#L73">reduction</a> (ε &lt; 1/3)
│           │   └── <a href="../../TFNP/Results/PPAD/PolymatrixWSNE/Hardness.lean#L9">PolymatrixWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPolymatrixWSNEToPolymatrixWSNE.lean#L109">reduction</a>
│           │       └── <a href="../../TFNP/Results/PPAD/LinearFixpoint/Hardness.lean#L9">LinearFixpoint</a> · <a href="../../TFNP/Reductions/PolymatrixWSNEToLinearFixpoint.lean#L96">reduction</a> (ε = 1/4)
│           │           └── <a href="../../TFNP/Results/PPAD/Brouwer/Hardness.lean#L8">Brouwer</a> · <a href="../../TFNP/Reductions/LinearFixpointToBrouwer.lean#L59">reduction</a>
│           │               └── <a href="../../TFNP/Results/PPAD/KuhnSperner/Hardness.lean#L8">KuhnSperner</a> · <a href="../../TFNP/Reductions/BrouwerToKuhnSperner.lean#L160">reduction</a>
│           └── <a href="../../TFNP/Results/PPAD/RePolymatrix/Hardness.lean#L19">RePolymatrix</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToRePolymatrix.lean#L67">reduction</a> (ε &lt; 1/2)
│               └── <a href="../../TFNP/Results/PPAD/ReBimatrix/Hardness.lean#L19">ReBimatrix</a> · <a href="../../TFNP/Reductions/RePolymatrixToReBimatrix.lean#L23">reduction</a> (tolerance δ/(24m), δ &lt; 1/2)
│                   ├── <a href="../../TFNP/Results/PPAD/Bimatrix/Hardness.lean#L13">Bimatrix</a> · <a href="../../TFNP/Reductions/ReBimatrixToBimatrix.lean#L46">reduction</a> (δ = 0)
│                   └── <a href="../../TFNP/Results/PPAD/SparseWinLoseBimatrixWSNE/Hardness.lean#L11">SparseWinLoseBimatrixWSNE</a> · <a href="../../TFNP/Reductions/ReBimatrixToSparseWinLoseBimatrixWSNE.lean#L50">reduction</a> (column simulations, source coefficient δ = 1/4)
│                       └── <a href="../../TFNP/Results/PPAD/SparseWinLoseBimatrix/Hardness.lean#L12">SparseWinLoseBimatrix</a> · <a href="../../TFNP/Reductions/SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix.lean#L26">reduction</a> (Nash tolerance ε²/8)
├── <a href="../../TFNP/Results/PPAD/DiscreteBrouwer2D/Hardness.lean#L8">DiscreteBrouwer2D</a> · <a href="../../TFNP/Reductions/EndOfLineToDiscreteBrouwer2D.lean#L19">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/PathPolymatrixNash/Hardness.lean#L8">PathPolymatrixNash</a> · <a href="../../TFNP/Reductions/DiscreteBrouwer2DToPathPolymatrixNash.lean#L25">reduction</a> (action bound 400)
├── <a href="../../TFNP/Results/PPAD/Leaf/Hardness.lean#L8">Leaf</a> · <a href="../../TFNP/Reductions/EndOfLineToLeaf.lean#L33">reduction</a>
└── <a href="../../TFNP/Results/PPAD/Pigeon/Hardness.lean#L8">Pigeon</a> · <a href="../../TFNP/Reductions/EndOfLineToPigeon.lean#L32">reduction</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/PPAD/EndOfLine/Containment.lean#L10">EndOfLine</a>
├── <a href="../../TFNP/Results/PPAD/KuhnSperner/Containment.lean#L9">KuhnSperner</a> · <a href="../../TFNP/Reductions/KuhnSpernerToEndOfLine.lean#L159">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/Brouwer/Containment.lean#L9">Brouwer</a> · <a href="../../TFNP/Reductions/BrouwerToKuhnSperner.lean#L160">reduction</a>
│       ├── <a href="../../TFNP/Results/PPAD/GraphicalGameWSNE/Containment.lean">GraphicalGameWSNE</a> · <a href="../../TFNP/Reductions/GraphicalGameToBrouwer.lean">reduction</a> (ε &gt; 0)
│       │   └── <a href="../../TFNP/Results/PPAD/GraphicalGameNash/Containment.lean">GraphicalGameNash</a> · <a href="../../TFNP/Reductions/GraphicalGameNashToWSNE.lean">reduction</a>
│       └── <a href="../../TFNP/Results/PPAD/LinearFixpoint/Containment.lean#L9">LinearFixpoint</a> · <a href="../../TFNP/Reductions/LinearFixpointToBrouwer.lean#L59">reduction</a>
│           ├── <a href="../../TFNP/Results/PPAD/PolymatrixWSNE/Containment.lean#L9">PolymatrixWSNE</a> · <a href="../../TFNP/Reductions/PolymatrixWSNEToLinearFixpoint.lean#L96">reduction</a> (ε ≥ 0)
│           │   └── <a href="../../TFNP/Results/PPAD/RestrictedPolymatrixWSNE/Containment.lean#L9">RestrictedPolymatrixWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPolymatrixWSNEToPolymatrixWSNE.lean#L109">reduction</a>
│           │       └── <a href="../../TFNP/Results/PPAD/RestrictedPureCircuit/Containment.lean#L9">RestrictedPureCircuit</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToRestrictedPolymatrixWSNE.lean#L73">reduction</a> (ε = 1/4)
│           │           └── <a href="../../TFNP/Results/PPAD/PureCircuit/Containment.lean#L8">PureCircuit</a> · <a href="../../TFNP/Reductions/PureCircuitToRestrictedPureCircuit.lean#L75">reduction</a>
│           │               └── <a href="../../TFNP/Results/PPAD/StrongSperner/Containment.lean#L8">StrongSperner</a> · <a href="../../TFNP/Reductions/StrongSpernerToPureCircuit.lean#L306">reduction</a>
│           ├── <a href="../../TFNP/Results/PPAD/PathPolymatrixNash/Containment.lean#L9">PathPolymatrixNash</a> · <a href="../../TFNP/Reductions/PolymatrixWSNEToLinearFixpoint.lean#L82">reduction</a> (exact Nash)
│           │   └── <a href="../../TFNP/Results/PPAD/DiscreteBrouwer2D/Containment.lean#L8">DiscreteBrouwer2D</a> · <a href="../../TFNP/Reductions/DiscreteBrouwer2DToPathPolymatrixNash.lean#L25">reduction</a>
│           ├── <a href="../../TFNP/Results/PPAD/QuadraticKKT/Containment.lean#L8">QuadraticKKT</a> · <a href="../../TFNP/Reductions/QuadraticKKTToLinearFixpoint.lean#L73">reduction</a> (projected gradient)
│           └── <a href="../../TFNP/Results/PPAD/Bimatrix/Containment.lean#L9">Bimatrix</a> · <a href="../../TFNP/Reductions/BimatrixToLinearFixpoint.lean#L38">reduction</a> (exact Nash)
│               └── <a href="../../TFNP/Results/PPAD/BimatrixNash/Containment.lean#L9">BimatrixNash</a> · <a href="../../TFNP/Reductions/BimatrixNashToBimatrix.lean#L46">reduction</a> (ε ≥ 0)
│                   ├── <a href="../../TFNP/Results/PPAD/BimatrixWSNE/Containment.lean#L11">BimatrixWSNE</a> · <a href="../../TFNP/Reductions/BimatrixWSNEToBimatrixNash.lean#L95">reduction</a> (payoffs in [0,1], Nash tolerance ε²/8, ε > 0)
│                   └── <a href="../../TFNP/Results/PPAD/SparseWinLoseBimatrix/Containment.lean#L9">SparseWinLoseBimatrix</a> · <a href="../../TFNP/Reductions/SparseWinLoseBimatrixToBimatrixNash.lean#L19">reduction</a>
│                       └── <a href="../../TFNP/Results/PPAD/SparseWinLoseBimatrixWSNE/Containment.lean#L11">SparseWinLoseBimatrixWSNE</a> · <a href="../../TFNP/Reductions/SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix.lean#L26">reduction</a> (Nash tolerance ε²/8, ε > 0)
├── <a href="../../TFNP/Results/PPAD/ContinuousLocalOpt/Containment.lean#L9">ContinuousLocalOpt</a> · <a href="../../TFNP/Reductions/ContinuousLocalOptToEndOfLine.lean#L107">reduction</a>
├── <a href="../../TFNP/Results/PPAD/EndOfPotentialLine/Containment.lean#L7">EndOfPotentialLine</a> · <a href="../../TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean#L50">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/UniqueEndOfPotentialLine/Containment.lean#L7">UniqueEndOfPotentialLine</a> · <a href="../../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean#L27">reduction</a>
└── <a href="../../TFNP/Results/PPAD/SinkOfDagOrEndOfLine/Containment.lean#L8">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Problems/EitherSolution.lean#L112">project EndOfLine</a>
</pre>

The two polymatrix WSNE problems use fixed rational additive ε. Hardness holds for ε < 1/3, membership for ε ≥ 0, and completeness for 0 ≤ ε < 1/3. The restricted games have two actions per player, a bipartite interaction graph, and maximum degree three. The two uses of ε = 1/4 connect the parameter-free problems on either side of the games. Leaf and Pigeon also appear as the anchors of [PPA](PPA.md) and [PPP](PPP.md).

Both bimatrix WSNE reductions lower the target tolerance to ε²/8, then recover a well-supported profile by reallocating probability. Sparse approximate Nash equilibrium drops the payoff and sparsity restrictions to reach `BimatrixNash`, keeping the same matrices and tolerance. `BimatrixNash` reduces to exact `Bimatrix`, since an exact equilibrium meets any nonnegative tolerance. The hardness direction for exact `Bimatrix` uses the restricted {0,1,2,8} game at zero tolerance.

For path polymatrix games, the hardness reduction simulates a width-eight arithmetic program in a caterpillar with 20 actions per player and pairs spine players with neighboring leaves. Recovery uses both marginals of each joint strategy. The containment proof uses the same simplex projection as general polymatrix WSNE, at tolerance zero. [Paper, Theorem 17](https://arxiv.org/html/2002.12119v2#S6)


Both graphical-game reductions from RestrictedPureCircuit produce win-lose games. The containment reductions apply to all normalized payoff tables, including win-lose instances. [Paper, Sections 3 and 4](https://arxiv.org/html/2209.15151v1)
