# PPAD reduction map

The defining problem for PPAD is **EndOfLine**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/PPAD.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/PPAD/EndOfLine/Hardness.lean#L10">EndOfLine</a>
├── <a href="../../TFNP/Results/PPAD/StrongSperner/Hardness.lean#L8">StrongSperner</a> · <a href="../../TFNP/Reductions/EndOfLineToStrongSperner.lean#L30">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/PureCircuit/Hardness.lean#L8">PureCircuit</a> · <a href="../../TFNP/Reductions/StrongSpernerToPureCircuit.lean#L306">reduction</a>
│       └── <a href="../../TFNP/Results/PPAD/RestrictedPureCircuit/Hardness.lean#L8">RestrictedPureCircuit</a> · <a href="../../TFNP/Reductions/PureCircuitToRestrictedPureCircuit.lean#L75">reduction</a>
│           ├── <a href="../../TFNP/Results/PPAD/RestrictedPolymatrixWSNE/Hardness.lean#L19">RestrictedPolymatrixWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToRestrictedPolymatrixWSNE.lean#L73">reduction</a> (ε &lt; 1/3)
│           │   └── <a href="../../TFNP/Results/PPAD/PolymatrixWSNE/Hardness.lean#L9">PolymatrixWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPolymatrixWSNEToPolymatrixWSNE.lean#L109">reduction</a>
│           │       └── <a href="../../TFNP/Results/PPAD/LinearFixpoint/Hardness.lean#L9">LinearFixpoint</a> · <a href="../../TFNP/Reductions/PolymatrixWSNEToLinearFixpoint.lean#L91">reduction</a> (ε = 1/4)
│           │           └── <a href="../../TFNP/Results/PPAD/Brouwer/Hardness.lean#L8">Brouwer</a> · <a href="../../TFNP/Reductions/LinearFixpointToBrouwer.lean#L59">reduction</a>
│           │               └── <a href="../../TFNP/Results/PPAD/KuhnSperner/Hardness.lean#L8">KuhnSperner</a> · <a href="../../TFNP/Reductions/BrouwerToKuhnSperner.lean#L160">reduction</a>
│           └── <a href="../../TFNP/Results/PPAD/RePolymatrix/Hardness.lean#L19">RePolymatrix</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToRePolymatrix.lean#L67">reduction</a> (ε &lt; 1/2)
│               └── <a href="../../TFNP/Results/PPAD/ReBimatrix/Hardness.lean#L19">ReBimatrix</a> · <a href="../../TFNP/Reductions/RePolymatrixToReBimatrix.lean#L23">reduction</a> (tolerance δ/(24m), δ &lt; 1/2)
├── <a href="../../TFNP/Results/PPAD/Leaf/Hardness.lean#L8">Leaf</a> · <a href="../../TFNP/Reductions/EndOfLineToLeaf.lean#L33">reduction</a>
└── <a href="../../TFNP/Results/PPAD/Pigeon/Hardness.lean#L8">Pigeon</a> · <a href="../../TFNP/Reductions/EndOfLineToPigeon.lean#L32">reduction</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/PPAD/EndOfLine/Containment.lean#L10">EndOfLine</a>
├── <a href="../../TFNP/Results/PPAD/KuhnSperner/Containment.lean#L9">KuhnSperner</a> · <a href="../../TFNP/Reductions/KuhnSpernerToEndOfLine.lean#L159">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/Brouwer/Containment.lean#L9">Brouwer</a> · <a href="../../TFNP/Reductions/BrouwerToKuhnSperner.lean#L160">reduction</a>
│       └── <a href="../../TFNP/Results/PPAD/LinearFixpoint/Containment.lean#L9">LinearFixpoint</a> · <a href="../../TFNP/Reductions/LinearFixpointToBrouwer.lean#L59">reduction</a>
│           ├── <a href="../../TFNP/Results/PPAD/PolymatrixWSNE/Containment.lean#L9">PolymatrixWSNE</a> · <a href="../../TFNP/Reductions/PolymatrixWSNEToLinearFixpoint.lean#L91">reduction</a> (ε ≥ 0)
│           │   └── <a href="../../TFNP/Results/PPAD/RestrictedPolymatrixWSNE/Containment.lean#L9">RestrictedPolymatrixWSNE</a> · <a href="../../TFNP/Reductions/RestrictedPolymatrixWSNEToPolymatrixWSNE.lean#L109">reduction</a>
│           │       └── <a href="../../TFNP/Results/PPAD/RestrictedPureCircuit/Containment.lean#L9">RestrictedPureCircuit</a> · <a href="../../TFNP/Reductions/RestrictedPureCircuitToRestrictedPolymatrixWSNE.lean#L73">reduction</a> (ε = 1/4)
│           │           └── <a href="../../TFNP/Results/PPAD/PureCircuit/Containment.lean#L8">PureCircuit</a> · <a href="../../TFNP/Reductions/PureCircuitToRestrictedPureCircuit.lean#L75">reduction</a>
│           │               └── <a href="../../TFNP/Results/PPAD/StrongSperner/Containment.lean#L8">StrongSperner</a> · <a href="../../TFNP/Reductions/StrongSpernerToPureCircuit.lean#L306">reduction</a>
│           └── <a href="../../TFNP/Results/PPAD/BimatrixNash/Containment.lean#L9">BimatrixNash</a> · <a href="../../TFNP/Reductions/BimatrixNashToLinearFixpoint.lean#L64">reduction</a> (ε ≥ 0)
│               └── <a href="../../TFNP/Results/PPAD/SparseWinLoseBimatrix/Containment.lean#L9">SparseWinLoseBimatrix</a> · <a href="../../TFNP/Reductions/SparseWinLoseBimatrixToBimatrixNash.lean#L19">reduction</a>
│                   └── <a href="../../TFNP/Results/PPAD/SparseWinLoseBimatrixWSNE/Containment.lean#L11">SparseWinLoseBimatrixWSNE</a> · <a href="../../TFNP/Reductions/SparseWinLoseBimatrixWSNEToSparseWinLoseBimatrix.lean#L90">reduction</a> (Nash tolerance ε²/8, ε > 0)
├── <a href="../../TFNP/Results/PPAD/ContinuousLocalOpt/Containment.lean#L9">ContinuousLocalOpt</a> · <a href="../../TFNP/Reductions/ContinuousLocalOptToEndOfLine.lean#L107">reduction</a>
├── <a href="../../TFNP/Results/PPAD/EndOfPotentialLine/Containment.lean#L7">EndOfPotentialLine</a> · <a href="../../TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean#L50">reduction</a>
│   └── <a href="../../TFNP/Results/PPAD/UniqueEndOfPotentialLine/Containment.lean#L7">UniqueEndOfPotentialLine</a> · <a href="../../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean#L27">reduction</a>
└── <a href="../../TFNP/Results/PPAD/SinkOfDagOrEndOfLine/Containment.lean#L8">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Problems/EitherSolution.lean#L112">project EndOfLine</a>
</pre>

Both WSNE problems use fixed rational additive ε. Hardness holds for ε < 1/3, membership for ε ≥ 0, and completeness for 0 ≤ ε < 1/3. The restricted games have two actions per player, a bipartite interaction graph, and maximum degree three. The two uses of ε = 1/4 connect the parameter-free problems on either side of the games. Leaf and Pigeon also appear as the anchors of [PPA](PPA.md) and [PPP](PPP.md).

The sparse win–lose containment route passes through ordinary bimatrix games with arbitrary rational payoffs. The reduction to `BimatrixNash` keeps the two payoff matrices, the tolerance, and the equilibrium answer. The next reduction recovers an exact equilibrium from a linear fixed point, so the `BimatrixNash` containment theorem also covers tolerance zero.
