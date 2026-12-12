# Working on TFNPlib

The contributor supplies the mathematics. Take responsibility for the checkout, Lean tooling, implementation, and verification. Explain decisions about the theorem in the language of the paper.

## Build within the host's limits

TFNPlib uses substantial memory and disk space. Follow these rules for contribution builds.

- Build only the changed modules and the smallest public results that exercise them. Use explicit file targets with `:elabArts` and narrow imports in scratch files. Reserve bare `lake build` and `lake build TFNP` for maintainers preparing a release.
- Use the matching published PTime build and TFNPlib's on-demand `.ltar` cache when available. Check free disk space before a cold build, including space for unpacked outputs. [Release cache setup](docs/releases.md#use-a-published-release)
- Put each build and scratch check under a memory cap that covers Lake and its child processes, including Lean and Z3. Size it from available memory and leave room for the OS and other jobs. If the cap is reached, identify the active target, check cache reuse, and narrow the build or reduce overlap before retrying. [Capped build commands](CONTRIBUTING.md#build-the-modules-you-are-working-on)

## Contribution workflow

1. **Locate the claim.** Find the primary source or use the researcher's proof notes. Read the relevant entries in the [theorem index](docs/theorem-index.md), then inspect the linked Lean definitions and theorems. If the exact result exists, give its import, declaration, and hypotheses. If a difference in problem variant changes the claim and the source leaves the choice open, ask the researcher about that difference.
2. **Choose the route.** State the claim in ordinary mathematics and identify the missing directed reductions. For membership reduce the proposed problem to a known member. For hardness reduce a known hard problem to the proposed one. Reuse existing paths. Publish a problem when researchers could use it independently, for example as a class anchor, a standalone complexity question, or an endpoint for other reductions. Independent study in the literature is a strong signal. A problem can qualify on its first use in the library. Keep proof-specific stages with the reduction they serve. Use typed intermediate problems and certified steps as needed, and expose the composed reduction between public endpoints. [Module layout and citations](docs/module-layout.md)
3. **Implement the stated mathematics.** Use typed instances and answers, preserve the source's encoding sizes, and account for all accepted answers, including violation witnesses. Certify both maps with PTime and prove recovery for every accepted target answer. Keep routine Git and build choices local to the task. [Setup, certificate choices and submission](CONTRIBUTING.md) · [Worked reduction](docs/contributor-example.md)
4. **Check and hand back the result.** Build the changed modules and the most specific public result with warnings treated as errors. Publish the directions proved for each public problem on the route under `TFNP/Results/<Class>/<Problem>/`, add their catalogue imports and theorem-index entries, and cite the source. Give the researcher the precise theorem in words, the Lean declaration and import, the reduction route, and the command that passed. Identify any open obligation explicitly.
5. **Help submit the contribution.** Start local work from the public HTTPS checkout. When the researcher asks to submit, check GitHub authentication, walk them through browser sign-in if needed, and create or reuse their fork. Push the contribution branch to the fork and open the pull request against upstream. Return the link and explain how to respond to review. [Pull request procedure](CONTRIBUTING.md#open-a-pull-request)

Consult the class maps when choosing a route. Update each affected map as part of a new public reduction or a change to a published proof path, including when the same edge establishes facts in two different classes. [Reduction maps and editing conventions](docs/reduction-maps/README.md#updating-a-map)
