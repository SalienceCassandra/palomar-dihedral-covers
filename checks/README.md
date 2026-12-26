# Independent finite verification for S₃ and D₈

Run in this directory with Python 3.10 or newer and the standard library. Keep assertions enabled.

```sh
python3 -B check.py > check.log
tail -n 1 check.log
```

The program regenerates the CSV and JSON files from first principles and should exit with code zero and a final `PASS` line. It uses integer arithmetic for all decisions. It requires neither the original enumeration scripts nor Lean.

## Inputs and equivalence relations

Treat all tuple, representative and signature columns as **text** to preserve leading zeros. For S₃, indices 0 through 5 denote the one-line permutations 123, 132, 213, 231, 312, 321. Permutations act on column vectors. In D₈ of order eight, code 2i+j denotes rⁱsʲ, with r the counterclockwise quarter turn and s reflection in the horizontal axis. Code zero is the identity in both groups.

The first row and column of the normalized voltage grid are identities. The four digits fill the remaining square in row-major order. The program generates the subgroup of every tuple, keeping the generating assignments for the spectral and orbit tables. It reconstructs multiplication and inversion from faithful matrices and enumerates automorphisms by testing all identity-fixing permutations for multiplicativity.

Each `*_assignments.csv` lists every generating tuple, its smallest simultaneous conjugate, its smallest representative under the larger action, the spectral decision and the exact polynomials. The larger action allows all independent row and column permutations, inverse transpose, and deck group automorphisms. After changing the base, the new entry from a grid Z is Z₀₀ Zᵢ₀⁻¹ Zᵢⱼ Z₀ⱼ⁻¹. The code checks disjointness, coverage and invariance of the matrix polynomial and scalar polynomial multiset throughout each orbit. These are orbits for the specified equivalence of covers. Abstract graph isomorphisms are outside the enumeration.

## Spectral certificates

Each polynomial is det((t+8)I − BBᵀ) in descending coefficient order for the corresponding block biadjacency matrix B. The determinant is computed by summing signed permutation products, grouping partial polynomials by used columns. The new sign is the parity of the number of earlier columns larger than the appended column.

For S₃, the scalar sector is the sign character. The orthogonal permutation action splits as trivial plus standard, so exact division by (t−1)(t+8)² isolates the standard sector. For D₈ the three scalar sectors send (r,s) respectively to (−1,1), (1,−1), (−1,−1). The two-dimensional sector uses the signed permutation matrices of r and s.

The roots of each polynomial are real. Nonnegative coefficients exclude positive roots, and any monic polynomial with only nonpositive real roots has nonnegative coefficients by factorization. This decides the squared singular-value bound 8 exactly. The determinant column gives the constant term of the two-dimensional sector polynomial. In `*_orbits.csv`, the two interval endpoints divided by 10¹² enclose the largest new singular value over all sectors. Rational bisection tests the same coefficient condition after shifting t by the proposed squared bound minus 8.

| Group | Generating | Scalar pass | Full pass | Simultaneous conjugacy classes | Larger orbits |
|---|---:|---:|---:|---:|---:|
| S₃ | 1,170 | 1,170 | 1,170 | 195 | 10 |
| D₈ | 3,360 | 3,360 | 2,640 | 840 | 18 |

Exactly four D₈ orbits fail. Their representative, size and determinant are (0012, 144, −1024), (0112, 144, −512), (0120, 288, −256), (0130, 144, −1792).

## Word observations and witnesses

A conjugacy class is encoded by its smallest element index. For the connected tuples, the five entries of `signatures` in `summary.json` count distinct observations in the following order.

1. Four individual classes.
2. The individual classes and the six products xᵢxⱼ with i < j, in lexicographic index order.
3. The preceding data and the six quotients xᵢxⱼ⁻¹ with i < j in the same order.
4. The preceding data and all 24 ordered triples on distinct indices.
5. A separate enumeration of every signed word of length one or two, allowing repeated indices and both orders.

The program checks equality of the entire partitions at steps 2, 3 and 5. Step 4 separates all simultaneous conjugacy classes. The files `*_ambiguous_pairs.csv` give both representatives for every ambiguous step-3 signature, their larger orbits and spectral decisions, and a distinguishing triple of one-based indices with its two class values.

Of 155 S₃ pair signatures, 40 are ambiguous and 30 of these join distinct larger orbits. Of 720 D₈ pair signatures, 120 are ambiguous, 100 join distinct larger orbits and 40 give opposite spectral decisions. The remaining 80 ambiguous D₈ signatures agree on admissibility.

The `including_disconnected` field records a separate test over **all** four-tuples. Individual classes, rotation quotients and reflection products on like-type pairs induce the same partition as all signed short words. Each fibre equals the union of the simultaneous conjugates of x and of its entrywise inverse. For every mixed triple consisting of a rotation followed by two reflections, the code checks that the triple distinguishes the candidates exactly when the rotation and the product of reflections both differ from their inverses. It checks that such a triple exists precisely for a two-class fibre. This finite test covers these two groups at tuple length four.

The `witnesses` field gives the original D₈ pair 0125 (pass) and 0121 (fail), distinguishable by a pair, and the stronger pair 0127 (pass) and 0123 (fail), indistinguishable by all signed short words. In the latter pair x₂x₃x₄ is respectively 1 and r². Both passing tuples lie in orbit 0124 with determinant 5376, and both failing tuples in orbit 0120 with determinant −256.

## Independent pipeline

Run python3 -B newton.py for the integer Newton recurrence and python3 -B full_svd.py after check.py for the floating-point full-lift comparison. Both additional scripts use NumPy. The full-lift check compares individual outcomes against the exact table. The Newton calculation writes verified_nonabelian.json. In the two-letter example the paper uses order 324, yielding 1 on 0123 and r² on 0127. The opposite order 234 reverses these values. Both are recorded in the JSON summary.

For the two-orbit fibres the check compares the ordered planar polynomial lists and verifies the counts in Proposition 5.4. They give 10 equal, 30 unequal but both admissible and 0 mixed for S₃. For D₈ the corresponding counts are 20, 60 and 40.
