# Reduction maps by class

Each map starts at the problem that defines the class. In the **hardness** tree, follow a path **away from** the root to see how the defining problem reduces to the problem of interest. In the **containment** tree, follow a path **toward** the root to see how a solution of the defining problem can be used to solve the problem of interest. The two paths can pass through different intermediate problems.

| Class map | Defining problem | A route to explore |
| --- | --- | --- |
| [PPAD](PPAD.md) | EndOfLine | StrongSperner and PureCircuit lead to polymatrix WSNE. The return passes through LinearFixpoint, Brouwer, and KuhnSperner. |
| [PPADS](PPADS.md) | SinkOfLine | Every SinkOfLine answer solves EndOfLine, giving PPAD ⊆ PPADS. |
| [PLS](PLS.md) | LocalOpt | CircuitFlip and SinkOfDag each reduce to LocalOpt in one direction and receive a reduction in the other. |
| [PPA](PPA.md) | Leaf | The path to fixed-tolerance Consensus Halving passes through Strong Tucker variants. The return passes through Tucker. |
| [PPP](PPP.md) | Pigeon | EndOfLine reduces to SinkOfLine, which reduces to Pigeon. This gives PPADS ⊆ PPP and PPAD ⊆ PPP. |
| [UEOPL](UEOPL.md) | UniqueEndOfPotentialLine | The route to OPDC uses a padded forward line. OPDC returns through an unpadded line. |
| [EOPL](EOPL.md) | EndOfPotentialLine | SinkOfDagOrEndOfLine reduces to the defining line problem via a ranked network. |
| [CLS](CLS.md) | ContinuousLocalOpt | The PPAD and PLS reductions combine to reach SinkOfDagOrEndOfLine. A continuous staircase gives the return from EndOfPotentialLine. |

Click a problem name for the classification theorem and the adjacent link for the step in its proof. When a route uses a generic projection or a class inclusion, the link identifies that construction or theorem. Each tree follows the published proofs for that class. The theorem index gives the problem variants, parameter statements, and class inclusions. [Theorem index](../theorem-index.md)

## Updating a map

- When a contribution proves a reduction or changes a proof route, update every class map that uses that step in the same contribution. For a new step A → B, place **B under A** when it transfers hardness to B. Place **A under B** when it transfers membership to A. For example, EndOfLine → Leaf occurs in both the [PPAD hardness tree](PPAD.md#hardness) and the [PPA containment tree](PPA.md#containment).
- In each tree, link the problem name to its class-specific `Hardness.lean` or `Containment.lean` theorem and the step to the checked reduction declaration. Show public intermediate problems. For proof-specific stages, link the composed edge between public problems and document the local steps in the reduction module. Label uses of class theorems and record parameter bounds or a particular choice of ε where they affect the route.
- If a new certified reduction connects problems on a map but its edge is outside the published proof trees, list it under **Other reductions** on that map as **A → B**, with its hypotheses and a link to the declaration. When a classification later uses it, move it into the corresponding tree. Add a newly defined class to the table above with a page rooted at its defining problem.
- Preview the trees and follow the links, including their line anchors, after editing. For completeness, trace one path in each direction at the same parameters. [Contribution workflow](../../CONTRIBUTING.md#review-and-submit)
