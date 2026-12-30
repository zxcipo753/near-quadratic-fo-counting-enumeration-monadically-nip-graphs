# First-Order Model Checking, Counting, and Constant-Delay Enumeration on Monadically NIP Graphs in Near-Quadratic Time

Qian Peng and Peiwei Wu · December 30, 2026  
Correspondence to [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Read the paper](main.pdf) · [LaTeX source](main.tex) · [Finite reference implementation](verify.py)

## Results

For each fixed first-order query on every monadically NIP graph class, one deterministic algorithm computes the exact answer count, decides sentences and prepares an iterator in $O((n+2)^2 \operatorname{polylog}(n+2))$ time. The logarithmic exponent is absolute. Worst-case delay is constant in the data size, including the first answer, empty output and exhaustion. The inputs are the adjacency matrix, optional unary marks and the formula. No sparsity promise, order, merge or flip sequence, or class oracle is required.

An answer is an ordered assignment to the displayed variables. Coordinates may coincide. For example, a pair with three common neighbors contributes one answer to the query asking whether a common neighbor exists. The count is over assignments of ordinary FO formulas. The iterator emits each assignment once.

On hereditary classes, a computable bound in the radius on the excluded orders of flipped crossings and comparability grids gives computable parameter factors. Unless parameterized Clique is FPT, each of the three tasks requires this condition for computable FPT bounds. The fixed-query result is unconditional. Section 10 distinguishes the direct hardness reductions outside monadic NIP from the failure of computable bounds inside it.

## Guide to the proof

- Sections 2–4 bound joint traces and construct a sequence of complete joins. The polynomial bound on local types has an exponent independent of the number of marks.
- Sections 5–6 recover short paths from their last join. The example on 14 vertices explains why even low-rank children keep the longer unary distance map.
- Section 7 corrects products of connected tuple counts by their actual component partitions. Section 8 obtains delay by splitting extensions into disjoint nonempty options.
- Section 9 separates the quadratic scans from all work that depends on the width. For each class and fixed query a bounded number of trials suffices without class advice.

The result concerns graphs with a binary edge relation. The extension to arbitrary monadically NIP structures of arity at least three remains open here. The related papers by Peng and Wu on [polynomial sparsification](https://doi.org/10.5281/zenodo.25781700) and [dense-input-time explicit sparsification](https://doi.org/10.5281/zenodo.25802632) concern monadically stable structures of arbitrary fixed arity. Neither stable sparsification theorem is used as a premise.

## Reproducibility

Run the following commands in this directory. Check the distributed hashes before rebuilding, since a local PDF build may change the file bytes.

```sh
shasum -a 256 -c SHA256SUMS.txt
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
tectonic -X compile main.tex
```

The Python program uses only the standard library and requires assertions to be enabled. The seven suites compare finite constructions with direct computations. A successful run ends with `PASS finite comparisons only`.

| Comparison | Number |
| --- | ---: |
| Connected count tables | 849 |
| FO query evaluations | 307 |
| Non-base iterator calls | 4,510 |

The transfer tests cover all labeled graphs on two through four vertices, with higher-rank queries on a subset and additional selected examples. Direct records recompute distances and quantify over vertices using the same unary labels. Final answers are checked independently against the original graph for set equality and multiplicity. The tests also exercise strict coarsenings, zero-weight products, piece recursion, and the nonemptiness of iterator options.

This is a finite reference implementation. Some tests use explicit chains, smaller groups or tighter splitting thresholds to exercise the transitions. Dense matrices, sets and exhaustive comparisons make the program unsuitable for benchmarking. It does not formalize infinite families or establish the asymptotic preprocessing or delay bounds. No proof-assistant archive is included.
