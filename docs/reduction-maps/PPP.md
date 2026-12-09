# PPP reduction map

The defining problem for PPP is **Pigeon**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/PPP.lean) · [All class maps](README.md)

## Hardness

Pigeon is PPP-hard by the identity reduction.

<pre>
<a href="../../TFNP/Results/PPP/Pigeon/Hardness.lean#L10">Pigeon</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/PPP/Pigeon/Containment.lean#L10">Pigeon</a>
└── <a href="../../TFNP/Results/PPP/EndOfLine/Containment.lean#L8">EndOfLine</a> · <a href="../../TFNP/Reductions/EndOfLineToPigeon.lean#L32">reduction</a>
</pre>

EndOfLine reduces to Pigeon, placing every PPAD problem in PPP by composition. [Class inclusion](../../TFNP/Results/Containments.lean#L29)
