# PPA reduction map

The defining problem for PPA is **Leaf**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/PPA.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/PPA/Leaf/Hardness.lean#L10">Leaf</a>
└── <a href="../../TFNP/Results/PPA/TwoDimensionalTucker/Hardness.lean#L9">TwoDimensionalTucker</a> · <a href="../../TFNP/Reductions/LeafToTwoDimensionalTucker.lean#L20">reduction</a>
    ├── <a href="../../TFNP/Results/PPA/Tucker/Hardness.lean#L8">Tucker</a> · <a href="../../TFNP/Reductions/TwoDimensionalTuckerToTucker.lean#L27">reduction</a>
    └── <a href="../../TFNP/Results/PPA/TwoDimensionalStrongTucker/Hardness.lean#L8">TwoDimensionalStrongTucker</a> · <a href="../../TFNP/Reductions/TwoDimensionalTuckerToTwoDimensionalStrongTucker.lean#L73">reduction</a>
        └── <a href="../../TFNP/Results/PPA/NDStrongTucker/Hardness.lean#L9">NDStrongTucker</a> · <a href="../../TFNP/Reductions/TwoDimensionalStrongTuckerToNDStrongTucker.lean#L20">reduction</a>
            └── <a href="../../TFNP/Results/PPA/ConsensusHalvingAt/Hardness.lean#L8">ConsensusHalvingAt</a> · <a href="../../TFNP/Reductions/NDStrongTuckerToConsensusHalvingAt.lean#L18">reduction</a> (0 &lt; ε &lt; 1/5)
                └── <a href="../../TFNP/Results/PPA/ConsensusHalving/Hardness.lean#L8">ConsensusHalving</a> · <a href="../../TFNP/Reductions/ConsensusHalvingAtToConsensusHalving.lean#L26">reduction</a> (ε = 1/10)
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/PPA/Leaf/Containment.lean#L10">Leaf</a>
├── <a href="../../TFNP/Results/PPA/Tucker/Containment.lean#L9">Tucker</a> · <a href="../../TFNP/Reductions/TuckerToLeaf.lean#L31">reduction</a>
│   ├── <a href="../../TFNP/Results/PPA/TwoDimensionalTucker/Containment.lean#L8">TwoDimensionalTucker</a> · <a href="../../TFNP/Reductions/TwoDimensionalTuckerToTucker.lean#L27">reduction</a>
│   │   └── <a href="../../TFNP/Results/PPA/TwoDimensionalStrongTucker/Containment.lean#L8">TwoDimensionalStrongTucker</a> · <a href="../../TFNP/Reductions/TwoDimensionalStrongTuckerToTwoDimensionalTucker.lean#L51">reduction</a>
│   └── <a href="../../TFNP/Results/PPA/ConsensusHalving/Containment.lean#L9">ConsensusHalving</a> · <a href="../../TFNP/Reductions/ConsensusHalvingToTucker.lean#L139">reduction</a>
│       └── <a href="../../TFNP/Results/PPA/ConsensusHalvingAt/Containment.lean#L8">ConsensusHalvingAt</a> · <a href="../../TFNP/Reductions/ConsensusHalvingAtToConsensusHalving.lean#L26">reduction</a>
│           └── <a href="../../TFNP/Results/PPA/NDStrongTucker/Containment.lean#L9">NDStrongTucker</a> · <a href="../../TFNP/Reductions/NDStrongTuckerToConsensusHalvingAt.lean#L18">reduction</a> (ε = 1/10)
└── <a href="../../TFNP/Results/PPA/EndOfLine/Containment.lean#L8">EndOfLine</a> · <a href="../../TFNP/Reductions/EndOfLineToLeaf.lean#L33">reduction</a>
</pre>

ConsensusHalvingAt fixes a rational tolerance, while ConsensusHalving receives it with the instance. Fixed-tolerance hardness requires a positive numerator and denominator and ε < 1/5. Membership holds for every fixed tolerance. The two ε = 1/10 steps show the particular choices used to prove variable-tolerance hardness and NDStrongTucker membership. [Fixed-tolerance theorem](../../TFNP/Results/PPA/ConsensusHalvingAt/Completeness.lean)
