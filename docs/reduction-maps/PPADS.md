# PPADS reduction map

The defining problem for PPADS is **SinkOfLine**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/PPADS.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/PPADS/SinkOfLine/Hardness.lean#L7">SinkOfLine</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/PPADS/SinkOfLine/Containment.lean#L7">SinkOfLine</a>
└── <a href="../../TFNP/Results/PPADS/EndOfLine/Containment.lean#L9">EndOfLine</a> · <a href="../../TFNP/Reductions/EndOfLineToSinkOfLine.lean#L12">reduction</a>
</pre>

Every SinkOfLine answer is also an EndOfLine answer on the same circuits. This gives [PPAD ⊆ PPADS](../../TFNP/Results/PPADS/EndOfLine/Containment.lean#L12). [PPAD containment tree](PPAD.md#containment)

## Other reductions

- [SinkOfLine → Pigeon](../../TFNP/Reductions/SinkOfLineToPigeon.lean#L21) proves [PPADS ⊆ PPP](../../TFNP/Results/PPP/SinkOfLine/Containment.lean#L12). [PPP containment tree](PPP.md#containment)
