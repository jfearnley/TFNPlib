# UEOPL reduction map

The defining problem for UEOPL is **UniqueEndOfPotentialLine**. Each problem name links to its proof for the indicated direction. [Class definition](../../TFNP/Classes/UEOPL.lean) · [All class maps](README.md)

## Hardness

Read from the root outward. Each parent reduces to its child.

<pre>
<a href="../../TFNP/Results/UEOPL/UniqueEndOfPotentialLine/Hardness.lean#L10">UniqueEndOfPotentialLine</a>
└── <a href="../../TFNP/Results/UEOPL/UniqueForwardEOPL/Hardness.lean#L8">UniqueForwardEOPL</a> · <a href="../../TFNP/Reductions/UniqueEndOfPotentialLineToUniqueForwardEOPL.lean#L96">reduction</a>
    └── <a href="../../TFNP/Results/UEOPL/UniqueForwardEOPLPlusOne/Hardness.lean#L8">UniqueForwardEOPLPlusOne</a> · <a href="../../TFNP/Reductions/UniqueForwardEOPLToUniqueForwardEOPLPlusOne.lean#L169">reduction</a>
        └── <a href="../../TFNP/Results/UEOPL/PaddedUniqueForwardEOPL/Hardness.lean#L9">PaddedUniqueForwardEOPL</a> · <a href="../../TFNP/Reductions/UniqueForwardEOPLPlusOneToPaddedUniqueForwardEOPL.lean#L15">reduction</a>
            └── <a href="../../TFNP/Results/UEOPL/OPDC/Hardness.lean#L9">OPDC</a> · <a href="../../TFNP/Reductions/PaddedUniqueForwardEOPLToOPDC.lean#L20">reduction</a>
</pre>

## Containment

Read toward the root. Each child reduces to its parent.

<pre>
<a href="../../TFNP/Results/UEOPL/UniqueEndOfPotentialLine/Containment.lean#L10">UniqueEndOfPotentialLine</a>
└── <a href="../../TFNP/Results/UEOPL/UniqueForwardEOPLPlusOne/Containment.lean#L8">UniqueForwardEOPLPlusOne</a> · <a href="../../TFNP/Reductions/UniqueForwardEOPLPlusOneToUniqueEndOfPotentialLine.lean#L21">reduction</a>
    └── <a href="../../TFNP/Results/UEOPL/UniqueForwardEOPL/Containment.lean#L8">UniqueForwardEOPL</a> · <a href="../../TFNP/Reductions/UniqueForwardEOPLToUniqueForwardEOPLPlusOne.lean#L169">reduction</a>
        └── <a href="../../TFNP/Results/UEOPL/OPDC/Containment.lean#L9">OPDC</a> · <a href="../../TFNP/Reductions/OPDCToUniqueForwardEOPL.lean#L24">reduction</a>
            └── <a href="../../TFNP/Results/UEOPL/SuperUniqueTarski/Containment.lean#L18">SuperUniqueTarski</a> · <a href="../../TFNP/Reductions/SuperUniqueTarskiToOPDC.lean#L31">reduction</a>
</pre>

The hardness route to OPDC subdivides the forward line into unit potential increments and pads it to a common last potential. In the return direction OPDC reduces to the unpadded forward-line problem. The padded variant has a [published hardness theorem](../../TFNP/Results/UEOPL/PaddedUniqueForwardEOPL/Hardness.lean).
