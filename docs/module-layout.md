# TFNPlib module layout

Use the same section order for each module of a given kind. A contributor reading a reduction should be able to find the instance map, answer recovery, both PTime certificates, and the theorem that connects them. The repository design fixes the import paths and the results to publish for each problem. [Repository layout and publication](design.md#repository-layout-and-publication)

## Common file header

Follow NPHardness's convention. Put the imports first, then a `/-! … -/` module docstring with a title and a brief account of the exact variant, construction, or theorem. Put `## References` at the end of that docstring when the file draws on the literature. Use `/-! ## … -/` for the major sections below and `/-- … -/` on declarations whose hypotheses or behavior merit explanation in Lean's hover text. A file with a single theorem can go straight from the module docstring to the theorem.

Put public problem bundles, reductions, and classification theorems in `namespace TFNP`. Put problem-specific types and helpers in the problem's namespace, such as `TFNP.StrongSperner`. Use the names below for the public exports so the reader can find them from the problem or reduction name.

## Shared data modules

**Place a definition according to what it assumes.** Use `TFNP/Data/` for representations and operations that make sense independently of a particular search problem. Name the module for the object it describes, such as `TFNP.Data.Polymatrix` or `TFNP.Data.Circuit.Boolean`. A shared model can start here with its first use. Keep dependencies directed from problems and reductions toward the shared model.

For example, payoff evaluation, player degree, and the embedding of two-action games into general polymatrix games belong with the polymatrix model. The degree-three support checker and the bipartition check belong with `Problems/RestrictedPolymatrixWSNE/`. The proof that a particular Pure-Circuit gadget meets those restrictions belongs with its reduction. Use hypotheses expressed in the shared model for generic lemmas. For example, the embedding preserves payoffs when interaction endpoints are in bounds, and the restricted problem proves that its checker supplies those bounds.

Define the representation or builder first, then the evaluation equations, validity and size lemmas, and reusable PTime certificates. Put expensive certificates in their own modules when callers can use the model without them.

## Problem modules

In `TFNP/Problems/<Problem>.lean`, the opening docstring tells the reader what an instance contains, what counts as an answer, and which restrictions affect the statement. For StrongSperner, this includes how the grid side is encoded and how the boundary condition is enforced.

1. **Search problem.** Define `Instance`, `Answer`, their encodings, and `IsSolution`. State what happens on malformed instances when the type admits them. Give `answerBound` and prove `answer_length_le` for every accepted answer. Package these declarations as `<Problem>.problem : Problem`. If a Boolean checker defines the relation, put it before `IsSolution`.
2. **Solution verifier.** Give the verifier, its input encoding, its PTime certificate, and the equivalence between acceptance and `IsSolution`. Package it with the problem, for example as `strongSperner : FNPProblem`. This is enough to state `InPPAD strongSperner` and prove it by reduction.
3. **Supporting results.** Put reusable characterizations of solutions and encoding lemmas here when their prerequisites permit. Omit this section when the problem is fully described above.

A class-defining problem additionally supplies totality when the class is declared. For an ordinary problem, publish the strongest membership theorem in its class result directory. For example, `strongSperner_inPPAD` belongs in `Results/PPAD/StrongSperner/Containment.lean`.

## Reduction modules

In `TFNP/Reductions/<Source>To<Target>.lean`, name both endpoint variants in the header. Describe how the construction builds a target instance and how an arbitrary valid target answer yields a source answer. State any parameter range or validity convention used by the construction.

If the route passes through a search problem that could be used independently, give it a `Problems/` module as the shared specification. Independent study in the literature is a strong signal, including when the contribution is the problem’s first use in TFNPlib. Give each edge between public problems its own reduction module and compose the public steps in the result. For example, `linearFixpoint_inPPAD` combines `linearFixpointToBrouwerReduction` with `brouwer_inPPAD`. Keep proof-specific stages under the enclosing reduction. Document their invariants and proof route in the public reduction module, and export the composed `Reduction` between its public endpoints. [Intermediate search problems](design.md#intermediate-search-problems)

1. **Certified reduction.** Define the builders and the two executable maps in dependency order. Supply a certificate for each map, keeping the chosen encodings in scope. Reuse an existing certificate or compose certificates where possible. For newly certified functions, choose ordinary or compact compilation according to how callers use the map. [Certificate choices](../CONTRIBUTING.md#reuse-ptime-certificates) Give `Reduction.ofCompiled` the `PairInput` adapter from the shared framed input to the recovery function's compiled input.
2. **Correctness.** Prove the local construction lemmas, then the implication `B.IsSolution (map x) z → A.IsSolution x (recover (x, z))` for every `x` and `z`. Cover each accepted target answer constructor, including violation witnesses where applicable.
3. **Public reduction.** Assemble the maps, certificates, and correctness proof as a single `Reduction A B` named in the source-to-target direction, for example `strongSpernerToPureCircuitReduction`.

When definitions and mathematical lemmas have clients of their own, give those
clients an import path that avoids compiling the certificates. For example,
`TFNP.Data.Circuit.RationalTrace.Basic` provides the circuit definitions,
executable evaluator and correctness theorems. `TFNP.Data.Circuit.RationalTrace`
adds its PTime export.

Long constructions can keep internal stages, gate lemmas, and builders under `TFNP/Reductions/<Source>To<Target>/`. The public file still exports the same reduction. Each supporting file documents the part of the construction it implements.

## Class and result modules

In `TFNP/Classes/<Class>.lean`, import the generic class machinery and the certified defining problem. Name the defining variant in the docstring, then declare the class, for example `tfnp_class PPAD from endOfLine`. This exports `PPAD`, `InPPAD`, `PPADHard`, and `PPADComplete`.

The three result files live in `TFNP/Results/<Class>/<Problem>/`. The header names the exact problem, hypotheses, and proof route. For an intermediate problem, its neighboring result and the connecting reduction usually suffice to describe that route.

| File | Imports and declaration order |
| --- | --- |
| `Containment.lean` | Import the verified source problem and the class. Supply the outgoing reduction to the defining problem, or compose an outgoing reduction with the target's containment theorem. Export the resulting classification, for example `pureCircuit_inPPAD`. |
| `Hardness.lean` | Import the incoming reduction from the defining problem, or a hardness theorem for the source and its reduction to this target. State any parameter hypotheses and export `pureCircuit_ppadHard`. Hardness can use the underlying `Problem` before its totality proof is available. |
| `Completeness.lean` | Import the two siblings. Apply their theorems at the same parameters and pair them. Export `pureCircuit_ppadComplete`. |

```lean
import TFNP.Results.PPAD.PureCircuit.Containment
import TFNP.Results.PPAD.PureCircuit.Hardness

/-!
# PPAD-completeness of PureCircuit

Membership follows via polymatrix WSNE and LinearFixpoint.
Hardness follows via StrongSperner.
-/
namespace TFNP

theorem pureCircuit_ppadComplete : PPADComplete pureCircuit :=
  ⟨pureCircuit_inPPAD, pureCircuit_ppadHard⟩

end TFNP
```

`TFNP/Results/Containments.lean` collects shared class inclusions. A result that needs a single reduction can import its class-and-problem containment module directly. `TFNP/Results/Collapse.lean` states class equalities by mutual inclusion and gives their reduction criteria. Name the reductions used for each nontrivial direction.

## Core modules and catalogue

| File | Contents in declaration order |
| --- | --- |
| `Core/Encodings.lean` | Fixed encodings, `Certified`, `PairInput`, then their assembly and compatibility lemmas. |
| `Core/Problem.lean` | The balanced `Problem` structure, `Verifier`, and `Total`. Bundle a verified relation as `FNPProblem` and a verified total relation as `TFNPProblem`. |
| `Core/Definitions.lean` | The two-map `Reduction` structure, the reducibility notation `≤ₛ`, and the totality transfer lemma `Reduction.total`. |
| `Core/Composition.lean` | Identity and composition of certified reductions, their map and recovery equations, and the reflexivity and transitivity lemmas. |
| `Core/Classes.lean` | `SearchClass`, `GeneratedBy`, `HardFor`, and `CompleteFor`, followed by the transfer laws and the `tfnp_class` command. |
| `TFNP.lean` | Import the public result modules, including class containments and independently published one-direction results. A new classification also gets a link in the problem-first theorem index. |

Reuse the shared evaluators and their certificates when a reduction reads a circuit. The Boolean modules also provide NAND lowering and output routing. Rational evaluation uses the shared trace certificates and the size bound appropriate to the circuit format. [Boolean evaluation](../TFNP/Data/Circuit/BooleanEvaluation.lean) · [NAND compilation](../TFNP/Data/Circuit/NandCompilation.lean) · [Weighted rational evaluation](../TFNP/Data/Circuit/RationalTrace/WeightedEvaluation.lean)

## Citing the literature

Cite the primary source in the module that introduces a published problem variant, class definition, reduction, or theorem. Give the authors, title, a stable DOI or versioned preprint link, and the definition, lemma, theorem, or section used. Say what the source contributes. If the Lean version changes a convention that affects the statement, describe the change and point to the proof that connects the formulations.

For example, the header of `RestrictedPureCircuitToRestrictedPolymatrixWSNE.lean` can use the following docstring.

```lean
/-!
# Restricted PureCircuit to two-action polymatrix WSNE

Each circuit variable becomes a player. From any additive ε-WSNE of the
constructed game we recover an assignment satisfying every gate, for each
fixed rational 0 ≤ ε < 1/3.

## References

Deligkas, Fearnley, Hollender and Melissourgos give the gate and graph
restrictions in Corollary 2.3 and the game construction in the proof of
Theorem 4.3 (§4.3.2). [Pure-Circuit: Tight Inapproximability for PPAD](https://arxiv.org/pdf/2209.15149v3).
-/
```

When different declarations use different papers or lemmas, identify the relevant source in each declaration's docstring. A result obtained by composing library theorems can name those theorems and refer readers to the modules that document the constructions. For the WSNE completeness result, attribute the game hardness construction to Theorem 4.3 and identify the separate fixed-point route used for membership. Routine encoding helpers and catalogue imports need only their Lean dependencies. Carry the source for each published variant or proof route into its theorem-index entry.
