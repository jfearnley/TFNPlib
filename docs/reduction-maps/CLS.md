# CLS reduction map

The defining problem for CLS is **ContinuousLocalOpt**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/CLS.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/CLS/ContinuousLocalOpt/Hardness.lean#L7">ContinuousLocalOpt</a>
└── <a href="../../TFNP/Results/CLS/SinkOfDagOrEndOfLine/Hardness.lean#L7">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Results/EitherSolution.lean#L9">via PPAD ∩ PLS</a>
    └── <a href="../../TFNP/Results/CLS/EndOfPotentialLine/Hardness.lean#L7">EndOfPotentialLine</a> · <a href="../../TFNP/Reductions/SinkOfDagOrEndOfLineToEndOfPotentialLine.lean#L84">reduction</a>
        └── <a href="../../TFNP/Results/CLS/QuadraticKKT/Hardness.lean#L9">QuadraticKKT</a> · <a href="../../TFNP/Reductions/EndOfPotentialLineToQuadraticKKT.lean#L40">reduction</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/CLS/ContinuousLocalOpt/Containment.lean#L7">ContinuousLocalOpt</a>
├── <a href="../../TFNP/Results/CLS/QuadraticKKT/Containment.lean#L9">QuadraticKKT</a> · <a href="../../TFNP/Results/Collapse.lean#L26">via PPAD ∩ PLS</a>
└── <a href="../../TFNP/Results/CLS/EndOfPotentialLine/Containment.lean#L9">EndOfPotentialLine</a> · <a href="../../TFNP/Reductions/EndOfPotentialLineToContinuousLocalOpt.lean#L66">reduction</a>
    ├── <a href="../../TFNP/Results/CLS/SinkOfDagOrEndOfLine/Containment.lean#L8">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Reductions/SinkOfDagOrEndOfLineToEndOfPotentialLine.lean#L84">reduction</a>
    └── <a href="../../TFNP/Results/CLS/UniqueEndOfPotentialLine/Containment.lean#L8">UniqueEndOfPotentialLine</a> · <a href="../../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean#L27">reduction</a>
</pre>

The step from ContinuousLocalOpt to SinkOfDagOrEndOfLine uses both halves of PPAD ∩ PLS. The PPAD half gives an EndOfLine instance. The PLS half gives a LocalOpt instance, which reduces to SinkOfDag. The intersection theorem packages these two instances together and accepts a solution to either. [ContinuousLocalOpt → EndOfLine](../../TFNP/Reductions/ContinuousLocalOptToEndOfLine.lean#L107) · [ContinuousLocalOpt → LocalOpt](../../TFNP/Reductions/ContinuousLocalOptToLocalOpt.lean#L79) · [LocalOpt → SinkOfDag](../../TFNP/Reductions/LocalOptToSinkOfDag.lean#L95) · [Intersection theorem](../../TFNP/Results/EitherSolution.lean#L9)

The ranked-network reduction takes the pair to EndOfPotentialLine. The return route uses the continuous staircase from EndOfPotentialLine to ContinuousLocalOpt. Together these paths give [CLS = EOPL](../../TFNP/Results/Collapse.lean#L23).
