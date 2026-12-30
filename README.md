# A characterisation of graph-restrictive permutation groups

**Pablo Spiga** · [Paper](paper/PSV.pdf) · [LaTeX source](paper/PSV.tex) · [Formal statements](verification/GS.txt)

A finite transitive permutation group is graph-restrictive if and only if it is semiprimitive. This settles the conjecture of Potočnik, Spiga and Verret. The conjectures of Weiss and Praeger follow. More generally, when the local actions at the ends of an edge are both semiprimitive, the two degrees bound the order of the edge stabiliser. This also proves the Goldschmidt–Sims conjecture.

## What to check

| Scope | Command from the repository root |
| --- | --- |
| All theorems and corollaries of Section 1, including the two-type theorem | `sh verify-gs.sh --fresh` builds both Lean libraries, runs the five audits and replays GS with its imports |
| Original vertex-transitive PSV result | `bash verify.sh` replays the original offline export with Lean and Nanoda |
| File integrity | `sha256sum --quiet -c SHA256SUMS` |

For the first command, install elan and Git and allow network access for Lean and Mathlib on first use. Both are pinned to 4.37.1. See [RESTORE.md](RESTORE.md) for individual commands. The GitHub workflow checks the file hashes and runs the **original PSV replay only**. The full two-type proof is in the source files and has separate [verification records](verification/).

Start with [the statement check](audit/Statement.lean). It describes a permutation of the neighbours by an element fixing the vertex, writes out the condition on normal subgroups, and gives both main results with the stabilisers expressed as sets of elements. The file proves these versions from the results in the library.

## Results

The numbering refers to version 42 of the accompanying paper. The two-type relative theorem is the main input to all the bounds.

| Paper | Lean declaration | Source |
|---|---|---|
| Theorem 1.1, Potočnik–Spiga–Verret | `GS.psv` | [Vertex](GS/Vertex.lean) |
| Corollary 1.2, Weiss and Praeger | `GS.weiss_praeger` | [Vertex](GS/Vertex.lean) |
| Theorem 1.3, the vertex-transitive relative bound | `GS.vertex_relative` | [Vertex](GS/Vertex.lean) |
| Theorem 1.4, both semiprimitive local actions | `GS.semiprimitive` | [SectionEleven](GS/SectionEleven.lean) |
| Goldschmidt–Sims, both primitive local actions | `GS.goldschmidtSims` | [SectionEleven](GS/SectionEleven.lean) |
| Corollary 1.5, unordered pairs, both implications | `GS.Amalgam.locally_restrictive_iff` | [Paper](GS/Paper.lean) |
| Corollary 1.6, faithful amalgams | `GS.Amalgam.faithful_amalgams` | [AmalgamCosets](GS/AmalgamCosets.lean) |
| Theorem 1.7, the two-type relative bound | `GS.two_type` | [Paper](GS/Paper.lean) |

The formalisation proves existence of uniform bounds. It gives no numerical formula for the final bounds. The examples of Section 12 are separate illustrations and are outside this certificate. The formalisation was developed with the assistance of OpenAI's ChatGPT.

## Reading the statements

A group acts faithfully on the vertices of a connected simple graph and preserves adjacency. The graph may be infinite in the main theorems. Vertex stabilisers are finite. A bijection of a neighbour set with `Fin d` labels that star. The full and distinguished images use the same labelling. The two endpoints may have different valencies. The group need not interchange the endpoints or act transitively on the vertices.

* [Relative](GS/Relative.lean) defines `GS.Weak` for the local condition in (1.1). Only the full local action is required to be transitive. In particular the distinguished image can be trivial. Theorem 1.3 also assumes transitivity of the distinguished image.
* [Consequences](GS/Consequences.lean) defines the conclusion `GS.Estimates`. It bounds the pointwise edge stabiliser by c, the two vertex stabilisers by ac and bc, and the setwise edge stabiliser by 2c. The bound is chosen before the graph and its group.
* The two endpoint conditions and connectedness already force transitivity on edges. The proof lifts the action to the canonical biregular tree. The lifted group preserves the types, even when the valencies agree. [Reduction](GS/Reduction.lean) proves the result for arbitrary connected graphs from that tree bound.
* Lean uses left actions. [AmalgamCosets](GS/AmalgamCosets.lean) proves that the permutation labelled by g on right cosets is right multiplication by the inverse of g. The subgroup identification is a multiplicative equivalence. The hypothesis `NoCommon` quantifies over normal subgroups in the two factors matching under this identification.
* In Corollary 1.5 both degrees are at least two. The statement quantifies over all finite connected simple graphs with the specified unordered pair on every edge. [Paper](GS/Paper.lean) proves the equivalence with specifying the pair at one oriented edge. Both finite applications use groups and vertex sets in Lean's `Type`.

## Proof guide

[GS.lean](GS.lean) imports the two-type proof. [PSV.lean](PSV.lean) retains the original vertex-transitive proof, including its finite converse. The GS library reuses lemmas from PSV and adapts the argument to the two types. The following are useful entry points for comparing the mathematics with the paper.

| Sections | Files and argument |
|---|---|
| 2 | [Tree](GS/Tree.lean), [Reduction](GS/Reduction.lean), [SectionTwo](GS/SectionTwo.lean). Covering, finite stabilisers, small conjugacy classes and critical paths. |
| 3–5 | [SectionThree](GS/SectionThree.lean), [SectionFour](GS/SectionFour.lean), [SectionFive](GS/SectionFive.lean). Limiting actions, commuting conjugates and the centraliser lattice. |
| 6–7 | [SectionSix](GS/SectionSix.lean), [SectionSeven](GS/SectionSeven.lean). Smaller tree, compatible quotients and finiteness of the fixed set. The induction parameter is the sum of the two valencies. |
| 8 | [PathSpace](GS/PathSpace.lean), [Recenter](GS/Recenter.lean), [SectionEight](GS/SectionEight.lean). A line records a neighbour of the opposite anchor. This permits an invertible stationary change of root for unequal valencies. The subdegree estimate is directed. |
| 9–10 | [SectionNine](GS/SectionNine.lean), [SectionTen](GS/SectionTen.lean). The recurrent sets coincide almost surely and are infinite. Rotation uses the pointwise stabiliser of the edge joining the anchors. |
| 11 | [Means](GS/Means.lean), [NoLoss](GS/NoLoss.lean), [SectionEleven](GS/SectionEleven.lean). The initial cost depends on the root. The index comparison produces a mover fixing the recurrent set pointwise, giving the contradiction. |

The formal argument for the applications is self-contained relative to the project and Mathlib. [Completion](GS/Completion.lean) and [Bipartite](GS/Bipartite.lean) construct a finite completion with exact intersection and its connected coset graph. For necessity in Corollary 1.5, [PairNecessity](GS/PairNecessity.lean) constructs unbounded finite witnesses. The cycle in [RowShift](GS/RowShift.lean) links copies of the second permutation action. [RowPropagation](GS/RowPropagation.lean) proves that a common normal subgroup must be trivial.

See [RESTORE.md](RESTORE.md) for reproduction instructions and [verification](verification) for the recorded checks. A successful kernel check establishes the formal statements. The comparison with the prose proof and the reading of the hypotheses remain mathematical checks.

## Original PSV certificate and offline replay

Use the full Lean 4.37.1 distribution, Bash, Python 3, gzip and either `sha256sum` or `shasum`. With the toolchain already installed, run the following from the repository root.

```bash
sha256sum -c SHA256SUMS
bash verify.sh
```

On macOS one may use `shasum -a 256 -c SHA256SUMS`. The export contains the dependencies needed for replay. A mathlib checkout is unnecessary for this check.

The script decompresses [the proof](certificate/PSV.ndjson.gz) in a temporary directory, checks its digest, and checks the inventory with [coverage.py](audit/coverage.py). It then submits the terms to Lean's kernel via `leanchecker --from-export` and to Nanoda using [this configuration](certificate/nanoda.json). The three permitted axioms are `propext`, `Classical.choice` and `Quot.sound`. The checksums establish file integrity. The two replays check the proofs. Comparing the statements with the mathematical definitions in the paper remains a task for the reader.

## Rebuilding the original PSV export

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

To typeset the paper, run `pdflatex PSV.tex` three times in [paper](paper/). The bibliography is in the source.

The paper describes the use of generative artificial intelligence. The Lean formalisation was also developed with the assistance of OpenAI's ChatGPT. The [notices](notices/) directory contains the upstream licence texts for Lean, mathlib and its dependencies. These notices apply to the respective upstream material.
