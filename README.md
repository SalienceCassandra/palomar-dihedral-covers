# Pair fibres in generalized dihedral groups and a spectral witness for the square group

**Cassandra Gustafson** · Independent researcher · 26 December 2026

[Revised manuscript](paper/DihedralCovers.pdf) · [LaTeX source](paper/DihedralCovers.tex) · [Finite checks](checks/README.md)

## 1. Mathematical account

A rotation has parameter u in an additive abelian group L, and a reflection has parameter a. Conjugation inverts all rotations together or keeps them fixed. It acts on reflection parameters with the same sign and adds a common element of 2L. Pair observations can lose the relation between the two signs. This proof determines exactly when they do.

The predicates Orbit, Pairs and Triple in the statement file use the actual group operation and conjugacy. The split of the indices into two families is detected by individual classes. Pairs compares singles and all ordered products and quotients. The remaining inverse words follow by taking inverses and cyclically exchanging factors, which preserves conjugacy for the exchange. A pair fibre is the union of the orbits represented by (u,a) and (−u,a). These are different precisely when some rotation and some reflection difference are each distinct from their own negatives. Those indices yield one resolving triple. There is no assumption that the tuple generates the group.

In the second namespace a square symmetry is an exponent modulo four and a reflection bit. The failing tuple is (1,s,r,rs) and the passing tuple is (1,s,r,r³s). The explicit finite test uses all eight possible conjugators. The triple in order 324 gives 1 and r², respectively. The planar function expands 8‖v‖² − ‖Bᵀv‖² using inverse group actions on the three two-component blocks. The scalar function uses the shared character values on r and s. In particular the negative value is −3 at (5,1,5,0,2,4). The connection between these concrete coordinates and the general theorem is explained in the paper. The two encodings are independent in Lean.

## 2. Scope of the formal result

The general result uses arbitrary index types for rotation and reflection slots. It needs neither finite generation nor a restriction on 2-torsion. Separate finite-coordinate theorems verify the short words and expanded shifted quadratic forms for the explicit D₈ example. The representation-theoretic passage to adjacency spectra, aggregate counts, and general finite-group observations in later sections are outside the Lean comparison.

The following declarations share intermediate steps. Their count does not measure the number of independent discoveries.

| Declaration | Manuscript | Formal assertion |
|---|---|---|
| DihedralObservation.orbit_iff | 5.1 | A common sign and one double translation characterize the orbit. |
| DihedralObservation.pair_fiber | 5.1 | All tuples with equal pair data lie in exactly the stated union of two candidate orbits. |
| DihedralObservation.pairs_iff | 5.1 | Independent choices of sign characterize equal pair data. |
| DihedralObservation.triple_separates_iff | 5.1 | A particular mixed triple separates the candidates exactly when both parameters have nonzero double. |
| DihedralObservation.one_triple | 5.1 | Once those indices are chosen, pairs and that triple characterize the orbit. |
| DihedralObservation.two_orbits | 5.1 | The two candidate orbits differ exactly under the two nonvanishing conditions. |
| DihedralObservation.ambiguity_iff | 5.1 | A nonconjugate tuple with the same pair data exists exactly in the ambiguous case. |
| DihedralObservation.triples_complete | 5.1 | The pairs and all rotation-reflection-reflection triples with distinct reflection slots suffice. |
| DihedralObservation.sparse_pairs_iff | 5.1 | One orientation of each like-type comparison plus all singleton classes suffices. |
| SquareWitness.words | 4.2 | All single and ordered signed pair classes agree, and the chosen triple takes two nonconjugate values. |
| SquareWitness.planar_failure | 4.2 | The failing planar form takes the value −3 at the given integer vector. |
| SquareWitness.planar_pass | 4.2 | The passing planar form dominates the sum of the six squares over a linearly ordered commutative ring. |
| SquareWitness.scalar_pass | 4.2 | The three common nontrivial scalar forms are nonnegative. |

## 3. Reproduction

Use the exact release in lean-toolchain and the dependency commits in lake-manifest.json. From the repository root on a supported Linux installation, run the following commands.

~~~sh
lake exe cache get
lake build Challenge Solution
lake env lean -DwarningAsError=true Solution.lean
lake comparator --config comparator.json
~~~

Challenge.lean contains intentional statement placeholders. The matching proofs in Solution.lean have no placeholders or additional axioms. To reproduce the axiom report, copy verification/AxiomAudit.txt to a temporary Lean file and run lake env lean on it after the build. The checks directory documents how to reproduce all finite tables. To typeset the manuscript, run pdflatex on DihedralCovers.tex three times from paper/.

## 4. Local verification

The local run reused pinned dependency artifacts, built both modules, exported them separately and ran Comparator on these local exports without its sandbox. The build and export steps are marked skipped inside the Comparator receipt because they were run before the comparison. See verification/build.log, verification/axioms.log and verification/local.json. The local configuration additionally requested con-ron in verified mode and NanoDa. The submitted comparator.json contains only the ordinary statement and axiom keys. A hosted service must rebuild independently.

## 5. Origin and credit

Cassandra Gustafson directed the research through natural-language questions and requested the revisions. OpenAI systems generated arguments, manuscript text, Lean code, tests and comparisons. The earlier exploratory work used ChatGPT. Exact historical model versions are unavailable.

Separate AI-assisted checks covered the mathematics, code and statement alignment. Local builds, axiom audits and Comparator checks on separately exported modules passed. No external human review or hosted Palomar result is claimed. Originality is not established by these checks.

The development is a revision of Paper 3 in the numerical diagonalization collection. See the manuscript bibliography and formalization.yaml for related work. This project is distributed under the [Apache License 2.0](LICENSE).
