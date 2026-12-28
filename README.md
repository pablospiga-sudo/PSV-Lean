# A characterisation of graph-restrictive permutation groups

**Pablo Spiga** · [Paper](paper/PSV.pdf) · [LaTeX source](paper/PSV.tex) · [Formal statements](audit/Statements.txt)

A finite transitive permutation group is graph-restrictive if and only if it is semiprimitive. The proof gives a bound for the order of a vertex stabiliser in terms of the valency alone in the semiprimitive case. The conjectures of Weiss and Praeger follow.

This repository contains the paper and its Lean formalisation. To read the formal statements without installing Lean, start with [the definitions and theorem statements printed by Lean](audit/Statements.txt). To check the exported proof, run `bash verify.sh` with Lean 4.37.1 installed.

## The principal results

| Paper | Lean declaration | What is bounded |
| --- | --- | --- |
| Theorem 1.1 | [`PSV.conjecture`](PSV/SectionTwelve.lean) | The order of an arc stabiliser, for a given local action on finite graphs |
| Corollary 1.2 | [`PSV.Paper.weiss_praeger`](PSV/Paper.lean) | The order of a finite vertex stabiliser, in terms of the valency, for quasiprimitive or primitive local actions |
| Theorem 1.3 | [`PSV.Paper.relative`](PSV/Paper.lean) | The order of a vertex stabiliser, in terms of the valency and the bound on the index of the normal subgroup |

The definitions are in [Local](PSV/Local.lean) and [Statements](PSV/Statements.lean). A bijection of the neighbourhood of a vertex with `Fin d` labels the points of the local action. The group acts faithfully on the vertices. The local permutation group is the **image** of the stabiliser. A single labelling is used for the images of both stabilisers in the relative theorem. The paper uses right actions and Lean uses left actions.

In [Paper](PSV/Paper.lean), `all_stars` transports the relative condition from one vertex to every vertex. In the proof of Corollary 1.2 one takes the normal subgroup to be the whole group. The resulting function of the valency is chosen before the graph and its group. Neither of these two statements assumes that the graph is finite.

The two directions of Theorem 1.1 are [`PSV.sufficiency`](PSV/SectionEleven.lean) and [`PSV.necessity`](PSV/SectionTwelve.lean). The second is the implication proved by Potočnik, Spiga and Verret in *On graph-restrictive permutation groups*, Theorem 4. The Lean proof constructs finite witnesses with arbitrarily large arc stabilisers for every transitive local action which fails to be semiprimitive. [Review12](audit/Review12.lean) spells out the equivalence and the witness statement without the main abbreviations.

**Numbering.** Some comments and module names follow an earlier draft. Its relative theorem is Theorem 1.3 here. The file `SectionTwelve.lean` deals with the previously known implication of Theorem 1.1. The two examples in Section 12 of this paper are proved in the text and are outside the scope of the formal verification.

## Checking the certificate offline

Use the full Lean 4.37.1 distribution, Bash, Python 3, gzip and either `sha256sum` or `shasum`. With the toolchain already installed, run the following from the repository root.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

On macOS one may use `shasum -a 256 -c SHA256SUMS`. The export contains the dependencies needed for replay. A mathlib checkout is unnecessary for this check.

The script decompresses [the proof](certificate/PSV.ndjson.gz) in a temporary directory, checks its digest, and checks the inventory with [coverage.py](audit/coverage.py). It then submits the terms to Lean's kernel via `leanchecker --from-export` and to Nanoda using [this configuration](certificate/nanoda.json). The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The checksums establish file integrity. The two replays check the proofs. Comparing the statements with the mathematical definitions in the paper remains a task for the reader.

## Rebuilding from the Lean sources

[lean-toolchain](lean-toolchain) and [lakefile.toml](lakefile.toml) specify Lean and mathlib v4.37.1. The first two commands below obtain the dependencies and compiled mathlib cache and need network access on a fresh machine.

```bash
lake update
lake exe cache get
bash reexport.sh
```

The last command runs [check.sh](check.sh) to build the library, compare the statements and review tests with their recorded outputs, and check the axiom dependencies of the 1,227 public theorems and lemmas in the inventory. It then exports the proof terms and the 197 additional declarations in [Definitions.txt](audit/Definitions.txt) and compares the resulting file byte for byte with the decompressed certificate. For the source checks alone use `bash check.sh`. To replay the compiled modules as well, run `lake env leanchecker -v PSV`.

To inspect the principal statements interactively, open [Inspect.lean](audit/Inspect.lean) or run `lake env lean audit/Inspect.lean` after building. The individual axiom reports are in [Dependencies.txt](audit/Dependencies.txt).

For additional checks, run `bash audit/review.sh` after building. These files are applications of the library, outside the inventory of 1,227 results. For instance, [Review11](audit/Review11.lean) deduces the bound for all semiprimitive local actions of degree $d$ directly from the relative theorem, with $A=G$ and $h=1$.

The [verification transcript](certificate/verification.txt) records both replays. The [additional checks](certificate/extra-checks.txt) record two further runs on the same decompressed file. The GitHub workflow checks the release hashes and runs the two offline proof checkers after installing Lean. To check the connection to the source files, use `bash reexport.sh` as above.

## Reading the proof

| Sections | Entry points |
| --- | --- |
| 2 | [Universal cover](PSV/Lift.lean), [finite stabilisers](PSV/SectionTwo.lean) |
| 3–4 | [Limiting actions](PSV/SectionThree.lean), [commuting algebras and ranks](PSV/SectionFour.lean) |
| 5–6 | [Centraliser lattice](PSV/SectionFive.lean), [reduction to a smaller tree](PSV/SectionSix.lean) |
| 7–8 | [Fixed elements](PSV/SectionSeven.lean), [stationary distribution](PSV/SectionEight.lean) |
| 9–10 | [Recurrence](PSV/SectionNine.lean), [rotation of a ray](PSV/SectionTen.lean) |
| 11 | [Final contradiction and relative bound](PSV/SectionEleven.lean) |

To typeset the paper, run `pdflatex PSV.tex` three times in [paper](paper/). The bibliography is in the source.

The paper describes the use of generative artificial intelligence. The Lean formalisation was also developed with the assistance of OpenAI's ChatGPT. The [notices](notices/) directory contains the upstream licence texts for Lean, mathlib and its dependencies. These notices apply to the respective upstream material.
