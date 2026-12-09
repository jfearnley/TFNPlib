# EOPL reduction map

The defining problem for EOPL is **EndOfPotentialLine**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/EOPL.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/EOPL/EndOfPotentialLine/Hardness.lean#L10">EndOfPotentialLine</a>
├── <a href="../../TFNP/Results/EOPL/ContinuousLocalOpt/Hardness.lean#L8">ContinuousLocalOpt</a> · <a href="../../TFNP/Reductions/EndOfPotentialLineToContinuousLocalOpt.lean#L66">reduction</a>
└── <a href="../../TFNP/Results/EOPL/SinkOfDagOrEndOfLine/Hardness.lean#L8">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Results/EitherSolution.lean#L9">via PPAD ∩ PLS</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/EOPL/EndOfPotentialLine/Containment.lean#L10">EndOfPotentialLine</a>
├── <a href="../../TFNP/Results/EOPL/SinkOfDagOrEndOfLine/Containment.lean#L8">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Reductions/SinkOfDagOrEndOfLineToEndOfPotentialLine.lean#L84">reduction</a>
│   └── <a href="../../TFNP/Results/EOPL/ContinuousLocalOpt/Containment.lean#L7">ContinuousLocalOpt</a> · <a href="../../TFNP/Results/EitherSolution.lean#L9">via PPAD ∩ PLS</a>
└── <a href="../../TFNP/Results/EOPL/UniqueEndOfPotentialLine/Containment.lean#L7">UniqueEndOfPotentialLine</a> · <a href="../../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean#L27">reduction</a>
</pre>

The step from EndOfPotentialLine to SinkOfDagOrEndOfLine uses both halves of PPAD ∩ PLS. The PPAD half gives an EndOfLine instance. The PLS half gives a LocalOpt instance, which reduces to SinkOfDag. The intersection theorem packages these two instances together and accepts a solution to either. [EndOfPotentialLine → EndOfLine](../../TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean#L50) · [EndOfPotentialLine → LocalOpt](../../TFNP/Reductions/EndOfPotentialLineToLocalOpt.lean#L34) · [LocalOpt → SinkOfDag](../../TFNP/Reductions/LocalOptToSinkOfDag.lean#L95) · [Intersection theorem](../../TFNP/Results/EitherSolution.lean#L9)

In the containment tree, ContinuousLocalOpt reaches the same paired problem using its PPAD and PLS memberships. The ranked-network reduction then takes the pair to EndOfPotentialLine. [CLS pairing](CLS.md#hardness) · [Class inclusion](../../TFNP/Results/Containments.lean#L78)
