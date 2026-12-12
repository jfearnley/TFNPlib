# Contributing to TFNPlib

To start a contribution, give your agent the repository URL, the result you want to formalize, and a paper reference or your proof notes. Include any restrictions or parameter bounds that affect the statement. Ask the agent to follow the steps below and the repository instructions. [Agent instructions](AGENTS.md)

## Set up a working copy

1. Open the existing TFNPlib checkout, or use `git clone` with the HTTPS URL from the repository's **Code** menu and enter the new directory. Run the commands below from the directory containing `lakefile.toml`. In a fresh clone, use `git switch -c my-result SOURCE_TAG` to work on a local branch based on a release. Replace `SOURCE_TAG` with the tag from the release notes. For work based on the current checkout, use `git switch -c my-result`. A public HTTPS clone and a local branch are enough to start formalizing.
2. Install Git and elan, the Lean toolchain manager, if needed. Run `lean --version` and `lake --version` in the checkout. Elan selects the version in `lean-toolchain`. Lake is Lean's build tool. Keep the dependency revisions recorded in `lake-manifest.json`. For new PTime certificates, also check `z3 --version`. PTime's tested solver is Z3 4.8.12. [Lean installation](https://lean-lang.org/install/manual/) · [Z3 release](https://github.com/Z3Prover/z3/releases/tag/z3-4.8.12)
3. On a published source release with artifacts for your platform, fetch the matching PTime build and enable TFNPlib's on-demand `.ltar` cache **before** the first TFNPlib build. Use the upstream repository and source tag from the release notes, including when working in a fork. Lake can then download the modules needed by your target. When a matching cache is unavailable, check free disk space before compiling the target's dependencies under a memory cap. [Release cache commands](docs/releases.md#use-a-published-release)
4. Check the setup with the capped build command below, targeting `TFNP/Core/Problem.lean:elabArts` or the first module your contribution needs. With a published cache, use `--no-build` on an unchanged target first to check reuse.

## Match the theorem to the library

Start with the [theorem index](docs/theorem-index.md) and read the problem definitions behind the nearest results. Compare the paper's instance representation, accepted witnesses, and parameters with those definitions. Record restrictions that affect the claim, such as binary versus unary precision, a fixed versus input tolerance, or the answers permitted when a promise fails. Cite the precise definition or theorem in the file that uses it. An unpublished construction can be identified as the contributor's own.

| Contribution | Proof to supply |
| --- | --- |
| A new problem | Define ordinary Lean instance and answer types, their encodings, and `IsSolution`. Bound the encoded length of **every** accepted answer polynomially in the encoded input length. Membership also needs a PTime-certified verifier equivalent to the entire relation. |
| A reduction from A to B | Compute a B instance from an A instance. Given the original instance and **any** accepted B answer, compute an accepted A answer. Certify both maps and prove this implication. |
| Membership or hardness | For membership, compose an outgoing reduction with the target's membership theorem. For hardness, compose an incoming reduction with the source's hardness theorem. The class-defining problem supplies a starting point for either direction. |
| Completeness | Prove both directions for the same problem and parameters. The completeness file imports the two direction files and pairs their results. |

Reductions to total problems transfer totality. An ordinary membership contribution therefore needs its verifier and reduction route. Reserve separate totality proofs for cases that use them, such as introducing a class-defining problem. Follow the [file layout](docs/module-layout.md) and the [worked reduction](docs/contributor-example.md) for the Lean declarations.

## Build the modules you are working on

A full TFNPlib build can take hours and use tens of GiB of disk space. For contribution work, use explicit file targets from the repository root. Bare `lake build` and `lake build TFNP` build the full catalogue. The `:elabArts` facet requests Lean elaboration artifacts for the selected module, plus the dependencies it needs.

Before starting an uncached build, check free disk space with `df -h .` and check the cache filesystem too if it is separate. The packed `.ltar` files expand into larger build outputs. Check available RAM and set a memory limit for the **whole build process tree**, including Lean, Z3, and other child processes.

On Linux with systemd user scopes and memory control enabled, define this helper in the shell where you build. Use the available column of `free -h` and leave headroom for the OS and other work. The `16G` below is an example cap for a machine with enough available memory.

```sh
tfnp_memory_cap=16G
tfnp_lake() {
  systemd-run --user --scope --property="MemoryMax=$tfnp_memory_cap" -- lake "$@"
}
```

On other setups, use the runner's or container's process-tree memory limit and run the same Lake arguments inside that limit. If a build runs out of memory under the cap, check which module was active, whether its prebuilt artifact can be used, and whether there are overlapping build jobs before retrying. [Systemd memory limits](https://www.freedesktop.org/software/systemd/man/latest/systemd.resource-control.html#MemoryMax=)

```sh
# One reduction and its certificates
tfnp_lake --wfail build TFNP/Reductions/EndOfPotentialLineToEndOfLine.lean:elabArts

# One containment result
tfnp_lake --wfail build TFNP/Results/PPAD/EndOfPotentialLine/Containment.lean:elabArts

# Both directions of a completeness result
tfnp_lake --wfail build TFNP/Results/PLS/CircuitFlip/Completeness.lean:elabArts
```

Lake also accepts module names such as `+TFNP.Results.PLS.CircuitFlip.Completeness:elabArts`. Pass several targets to one command when a contribution changes several modules. Their common dependencies can be reused in the same build.

For a scratch file, use `lake lean` to build its imports and check the file in one command. Import the specific problem, reduction, or result modules you need. `import TFNP` loads the full public catalogue.

```sh
tfnp_lake --wfail lean Scratch.lean -- -DwarningAsError=true
```

A completeness file checks both directions through its containment and hardness imports. During development, build the direction you are editing, then build the completeness file when both are ready. The first build can still be substantial for results with expensive shared certificates.

## Reuse PTime certificates

Supply a certificate for each map in a reduction. Choose its source from the
way downstream modules use the function.

| What the module needs | What to use |
| --- | --- |
| Definitions and mathematical lemmas | Import the source module, such as `TFNP.Data.Circuit.RationalTrace.Basic`. |
| An existing certificate at the required encodings | Pass it directly. Lean also accepts it for a definitionally equal wrapper. |
| A pipeline of certified functions | Use `second.comp first`. For two functions of the same input, use `PairCertificate.pair` for TFNPlib's framed product. |
| A helper that another `ptime_compile` invocation will call | Use ordinary `ptime_compile` to publish the reusable component. |
| A new final map whose certificate will be used directly | Use `ptime_compile_compact` to publish its TM certificate and polynomial-time theorem. |
| A class result that chains published reductions | Use `Reduction.comp` and build the specific result with its `:elabArts` target. |

When several final maps live in the same module, group them as
`ptime_compile_compact [map, recover]`. PTime can link earlier entries in the
group while compiling later entries. Keep ordinary compilation for any helper
with a compiler client outside the group, including generated compilation stages.

When changing compilation or imports to save space, measure the producer and
its affected callers together. Record the installed size and the Lake module
archive size. Building a caller of a compactly certified helper can compile
that helper again.

## Review and submit

Update the affected class maps whenever you prove a new public reduction or change a containment or hardness route. Link the checked reduction and the result that uses it, and record any parameter restrictions on the step. When the reduction has proof-specific stages, link the composed edge in the map and describe the stages in the reduction module. The maps include instructions for cross-class edges and alternative reductions. [Updating a map](docs/reduction-maps/README.md#updating-a-map)

Give a problem a public catalogue entry when it could be used independently of the reduction that introduces it. Study in other papers is a strong signal, even for a problem new to TFNPlib. Add the public result import to `TFNP.lean` and link the exact variant, proved directions, and source in the [theorem index](docs/theorem-index.md). A containment or hardness theorem is a contribution in its own right. Keep its imports independent of the opposite direction. Maintainers run `lake --wfail build TFNP` for the full catalogue at release.

Build each changed result or affected caller using its file target. Then check the theorem as a reader would use it. For example, this scratch file checks the type of the published PLS-completeness result and lists its axiom dependencies.

```lean
import TFNP.Results.PLS.CircuitFlip.Completeness

example : TFNP.PLSComplete TFNP.circuitFlip := TFNP.circuitFlip_plsComplete
#print axioms TFNP.circuitFlip_plsComplete
```

Save this as `Scratch.lean` and run `tfnp_lake --wfail lean Scratch.lean -- -DwarningAsError=true`. The CircuitFlip example reports the standard Lean axioms `propext`, `Classical.choice`, and `Quot.sound`. Repeat with the new theorem and import. Resolve any `sorry`, `admit`, or dependency on `sorryAx` in the proof. Prove the required lemmas, including the time certificates, without introducing axioms to stand in for them.

Give the researcher the statement in mathematical language, the source citation, and any convention that differs from the paper. Include the Lean import and theorem name, the reduction path, and the exact build command and outcome. For partial work, name the steps Lean checked and the remaining claim.

### Open a pull request

1. Review the mathematical statement with the researcher. Commit the source and documentation on the local contribution branch. Keep generated `.lake/` files and scratch proofs out of the commit.
2. When the researcher asks to submit, check GitHub sign-in. With GitHub CLI, use `gh auth status`. If sign-in is needed, open GitHub's browser flow with `gh auth login --web --git-protocol https` and tell the researcher what to approve in the browser. If the CLI is unavailable, use GitHub's web interface for the fork and pull request, with an authenticated Git remote for the push. [GitHub CLI sign-in](https://cli.github.com/manual/gh_auth_login)
3. Create or reuse the researcher's fork, their copy of TFNPlib on GitHub. Fetch upstream and check how the contribution branch relates to the upstream default branch. Resolve routine conflicts and rerun the targeted checks if the submitted code or its dependencies change. Ask the researcher if resolving a conflict would change the mathematical claim. Push the contribution branch to the fork.
4. Open the pull request with the original TFNPlib repository's default branch as the base and the fork's contribution branch as the head. In the description, give the mathematical claim, its source, the reduction route, and the exact targeted verification command. Give the researcher the pull request link and show them where review comments appear. [GitHub's fork pull request workflow](https://docs.github.com/en/pull-requests/how-tos/create-pull-requests/creating-a-pull-request-from-a-fork)
