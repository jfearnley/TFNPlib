# PLS reduction map

The defining problem for PLS is **LocalOpt**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/PLS.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/PLS/LocalOpt/Hardness.lean#L10">LocalOpt</a>
├── <a href="../../TFNP/Results/PLS/CircuitFlip/Hardness.lean#L8">CircuitFlip</a> · <a href="../../TFNP/Reductions/LocalOptToCircuitFlip.lean#L91">reduction</a>
└── <a href="../../TFNP/Results/PLS/SinkOfDag/Hardness.lean#L8">SinkOfDag</a> · <a href="../../TFNP/Reductions/LocalOptToSinkOfDag.lean#L95">reduction</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/PLS/LocalOpt/Containment.lean#L10">LocalOpt</a>
├── <a href="../../TFNP/Results/PLS/CircuitFlip/Containment.lean#L8">CircuitFlip</a> · <a href="../../TFNP/Reductions/CircuitFlipToLocalOpt.lean#L101">reduction</a>
├── <a href="../../TFNP/Results/PLS/SinkOfDag/Containment.lean#L8">SinkOfDag</a> · <a href="../../TFNP/Reductions/SinkOfDagToLocalOpt.lean#L35">reduction</a>
│   └── <a href="../../TFNP/Results/PLS/SinkOfDagOrEndOfLine/Containment.lean#L8">SinkOfDagOrEndOfLine</a> · <a href="../../TFNP/Problems/EitherSolution.lean#L104">project SinkOfDag</a>
├── <a href="../../TFNP/Results/PLS/ContinuousLocalOpt/Containment.lean#L9">ContinuousLocalOpt</a> · <a href="../../TFNP/Reductions/ContinuousLocalOptToLocalOpt.lean#L79">reduction</a>
├── <a href="../../TFNP/Results/PLS/QuadraticKKT/Containment.lean#L8">QuadraticKKT</a> · <a href="../../TFNP/Reductions/QuadraticKKTToLocalOpt.lean#L37">reduction</a> (coordinate moves and exact recovery)
└── <a href="../../TFNP/Results/PLS/EndOfPotentialLine/Containment.lean#L8">EndOfPotentialLine</a> · <a href="../../TFNP/Reductions/EndOfPotentialLineToLocalOpt.lean#L34">reduction</a>
    └── <a href="../../TFNP/Results/PLS/UniqueEndOfPotentialLine/Containment.lean#L7">UniqueEndOfPotentialLine</a> · <a href="../../TFNP/Reductions/UniqueEndOfPotentialLineToEndOfPotentialLine.lean#L27">reduction</a>
</pre>

CircuitFlip and SinkOfDag each have a checked reduction in both directions with LocalOpt. The membership proof for SinkOfDagOrEndOfLine takes its SinkOfDag component and then reduces that component to LocalOpt.
