# Checking the Goldschmidt–Sims Lean project

The source files in this directory accompany Pablo Spiga's paper *A characterisation of graph-restrictive permutation groups*. The formal statements are listed in [README.md](README.md). The formalisation includes the two-type theorem and its applications. The older offline certificate covers the original PSV result. Its separate replay command is `bash verify.sh`.

## Rebuild on Ubuntu

Use a shell in the directory containing this file, `lean-toolchain` and `lakefile.toml`. The first build needs elan, Git, the usual GNU command-line tools, network access and enough space for Lean and Mathlib. The version files select Lean 4.37.1 and Mathlib v4.37.1.

```sh
sh verify-gs.sh
```

This checks the file hashes, resolves dependencies on first use, builds both libraries and runs the five audit files. To include a replay into an empty Lean kernel environment, use `sh verify-gs.sh --fresh`. This extra step also replays imported declarations and can take considerably longer than the audits.

To perform the steps individually after extraction, run

```sh
sha256sum --quiet -c SHA256SUMS
lake update
lake exe cache get
lake build PSV GS
lake env lean -DwarningAsError=true audit/GS.lean
lake env lean -DwarningAsError=true audit/Statement.lean
lake env lean -DwarningAsError=true audit/All.lean
lake env lean -DwarningAsError=true audit/Inspect.lean
lake env lean -DwarningAsError=true audit/Axioms.lean
lake env leanchecker --fresh GS
```

The checksum file covers all other files distributed with the repository. Keep an unedited extraction for checking the original hashes. In a working copy, use `lake build PSV GS` after source edits.

## What was checked

* `verification/build.txt` records a clean build from re-extracted source with no pre-existing project objects. The local run reused the pinned external packages and their caches. The path entries in the local Lake manifest account for the dependency-source warning. The distributed project uses the Git dependency in `lakefile.toml` and omits the local manifest and caches.
* `verification/dependencies.txt` records each package revision, the SHA-256 of its downloaded source archive and a comparison of the Lean sources and configuration files with that archive.
* `verification/GS.txt` prints definitions, principal declarations and selected axiom reports. `verification/Statement.txt` covers the two elementwise formulations. `verification/All.txt` covers all imported declarations from both project libraries. The audit fails if it encounters an axiom other than `propext`, `Classical.choice` or `Quot.sound`.
* `verification/Inspect.txt` and `verification/Axioms.txt` are the original PSV inspections rerun against the same build. `verification/checks.txt` records the release checks and the kernel replay.

The proof is checked by Lean. The choice of formal statements and the differences between a formal proof and the exposition in the manuscript should be reviewed by reading the definitions and the guide.
