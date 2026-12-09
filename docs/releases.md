# TFNPlib release artifacts

## Use a published release

Start in a fresh checkout of TFNPlib at the source release tag, or on a branch based on that tag. The PTime archive, TFNPlib archive, and module artifacts must match your platform and the repository's Lean toolchain. The fetch helper uses `curl` and Python 3 with the `tarfile` data extraction filter (available in 3.12). In the example, replace `OWNER/TFNPlib` with the upstream GitHub owner and repository and `v0.1.0` with the actual **source** release tag. The release notes supply those values. Define `tfnp_lake` using the [capped build instructions](../CONTRIBUTING.md#build-the-modules-you-are-working-on).

```sh
tfnp_lake --wfail build @ptime:release
python3 scripts/release_cache.py fetch OWNER/TFNPlib v0.1.0
export LAKE_CONFIG="$PWD/.lake/tfnplib-release-cache.toml" LAKE_ARTIFACT_CACHE=true LAKE_RESTORE_ARTIFACTS=true
tfnp_lake --wfail build TFNP/Results/PLS/CircuitFlip/Completeness.lean:elabArts
```

The fetch command installs the small archive and registers the indexes for that baseline. Lake downloads individual module artifacts as it follows imports for your target. Keep the exports in the shell where you run Lake or launch your editor. An existing local `.lake/build` directory is preserved. To install a different baseline archive, use a fresh checkout or move the build directory aside first. Keep the ordinary targeted Lake commands for any platform without published artifacts.
