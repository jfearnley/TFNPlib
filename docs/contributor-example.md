# Contributing a certified reduction

The reduction from EndOfPotentialLine to EndOfLine shows the complete path from ordinary Lean functions to a class containment theorem. See the [reduction module](../TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean) and [module layout](module-layout.md).

1. **Use the existing problems.** The source instance contains an `EndOfLine.Instance` and a potential circuit. The target answer is either `invalidInstance` or `vertex v`. Both problem modules fix their encodings and accepted answers. [Source problem](../TFNP/Problems/EndOfPotentialLine.lean) · [Target problem](../TFNP/Problems/EndOfLine.lean)
2. **Define the two maps.** The instance map projects `input.line`. Recovery returns `.line v` on a valid source and target vertex `v`, or `.invalidInstance` when the source is invalid.
3. **Supply a certificate for each map.** The checked example declares `ptime_encoding recoveryEncoding : EndOfPotentialLine.Instance × EndOfLine.Answer` and runs `ptime_compile_compact [map, recover]`. Pass the certificates and `PairInput.ofCanonical` to `Reduction.ofCompiled`. For a new map, reuse an existing certificate at the same encodings when available. [Certificate choices](../CONTRIBUTING.md#reuse-ptime-certificates)
4. **Prove answer recovery.** A valid EndOfPotentialLine instance has a valid underlying line by `Instance.valid_line`. Therefore the target verifier cannot accept `.invalidInstance` in this branch. Every accepted target vertex satisfies the source's line-inconsistency test. The invalid-source branch returns the explicit invalid answer.
5. **State the classification.** The result `endOfPotentialLine_inPPAD` wraps the reduction in `Nonempty`. The class inclusion `eopl_subset_ppad` uses `GeneratedBy.subset_iff` with the same reduction. [Problem result](../TFNP/Results/PPAD/EndOfPotentialLine/Containment.lean) · [Class inclusion](../TFNP/Results/Containments.lean)

Build this reduction and its containment result from the repository root using the [capped Lake helper](../CONTRIBUTING.md#build-the-modules-you-are-working-on).

```sh
tfnp_lake --wfail build TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean:elabArts \
  TFNP/Results/PPAD/EndOfPotentialLine/Containment.lean:elabArts
```

For an example of composition, import the two reductions and pass the later reduction first.

```lean
import TFNP.Reductions.EndOfPotentialLineToEndOfLine
import TFNP.Reductions.UniqueEndOfPotentialLineToEndOfPotentialLine

open TFNP

example : Reduction UniqueEndOfPotentialLine.problem EndOfLine.problem :=
  endOfPotentialLineToEndOfLineReduction.comp uniqueEndOfPotentialLineToEndOfPotentialLineReduction
```

The composed reduction computes the same line instance and wraps the recovered EndOfPotentialLine answer as an inherited UniqueEndOfPotentialLine answer. The generic composition proof combines the PTime certificates and the recovery theorems.

Save the example in `Scratch.lean` and check it with `tfnp_lake --wfail lean Scratch.lean -- -DwarningAsError=true`. [Targeted build guide](../CONTRIBUTING.md)
