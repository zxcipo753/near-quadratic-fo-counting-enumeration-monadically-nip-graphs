# First-Order Model Checking, Counting, and Constant-Delay Enumeration on Monadically NIP Graphs in Near-Quadratic Time

Qian Peng and Peiwei Wu · December 30, 2026 · Version 1.0.1  
Corresponding author [Qian Peng](mailto:qianpeng@student.unimelb.edu.au)

[Manuscript source](main.tex) · [Finite checks](verify.py) · [Software citation](CITATION.cff) · [Original publication on Zenodo](https://doi.org/10.5281/zenodo.25804586)

## Results

For every fixed first-order query on every monadically NIP graph class, one deterministic algorithm decides sentences, counts ordered answers exactly and prepares duplicate-free enumeration in $O((n+2)^2)$ word operations. It takes an adjacency matrix, optional unary marks from a fixed palette, and the formula. It needs no supplied order, decomposition or class oracle. The worst-case delay is constant in the data size, including the first answer, empty output and exhaustion. The iterator imposes no order. A prefix supplied after preprocessing can also be tested for a completion, and its completions can be listed with the same delay.

Coordinates may coincide. For example, a pair with three common neighbors contributes one answer to the query asking whether a common neighbor exists. The same preprocessing computes the counts grouped by each single coordinate. In this example we obtain the number of partners of every vertex. A true sentence has one answer, the empty tuple.

For $g\ge 2$ specified free positions, constructing the full table of counts by those positions has a separate bound of $O((n+2)^{g+\varepsilon})$ for each fixed $\varepsilon>0$. Section 9 derives it by reusing the arithmetic operations on counts. This extension is proved analytically. The finite checker tests the single-coordinate case.

The word RAM supports Boolean operations and shifts on logarithmic-length words. Packing columns internally is included in the quadratic cost. With individually accessed matrix entries the exponent is necessary even for deciding whether the graph has an edge. Updating the counts one row at a time gives a simpler $O((n+2)^2\log(n+2))$ implementation.

For hereditary classes a computable bound on the excluded orders of flipped crossings and comparability grids gives computable parameter factors. Unless parameterized Clique is FPT, this condition is necessary for each of FPT decision, FPT exact counting and enumeration with FPT preprocessing and delay bounded by a computable function of $|\varphi|$, including the first answer and exhaustion. The fixed-query data bounds are unconditional.

## Guide to the argument

- Sections 2–3 bound joint traces and construct a short sequence of complete joins. A balanced tree adds columns with one bit per row in each word. A single guess for the trace factor suffices at each step.
- Section 4 gives a self-contained reproof of the [Dreier–Mählmann–Toruńczyk type theorem](https://arxiv.org/html/2611.08143v2#S5). The exponent is independent of the number of unary predicates. Their [Sections 9–14](https://arxiv.org/html/2611.08143v2#S9) and [Drabik et al.](https://arxiv.org/html/2602.23867v1#S5) supply structural precedents.
- Sections 5–6 use the last new edge on a short path to update an entire batch at once. On the 14-vertex path, the low-rank child must retain a longer distance map. Separated inputs are bounded one component at a time.
- Sections 7–8 correct global counts using all compatible coarsenings of the old components. Running the linear count recurrence backwards gives counts by vertex. A separate partition of extensions into nonempty options provides worst-case delay.
- Section 9 bounds the number of trials without class advice and extends the data bounds to fixed unary and binary signatures by a copy construction that preserves each answer. Section 10 uses the published [obstruction and interpretation theorems](https://doi.org/10.1145/3618260.3649739). The other structural and algorithmic bounds are proved in the paper.

## Related results

[Dreier, Mählmann and Toruńczyk](https://arxiv.org/html/2611.08143v2#S1) obtain sentence decision in $O(n^{3+\varepsilon})$ time for each fixed positive slack on the full graph promise. [Gajarský, Pilipczuk, Przybyszewski and Toruńczyk](https://arxiv.org/html/2206.08248#S1) give linear preprocessing and constant delay for graphs specified through a bounded-width contraction sequence. [Dreier, Gajarský and Pilipczuk](https://arxiv.org/html/2601.14906#S1) lift counting and enumeration to structurally bounded expansion with quartic preprocessing. [Grohe and Schweikardt](https://arxiv.org/html/1707.05945#S5) give almost-linear total counting on effectively nowhere dense classes. [Van Bergerem and Schweikardt](https://arxiv.org/html/2609.18875v2#S1) allow several grouping variables on that sparse promise.

Our papers on [polynomial sparsification](https://doi.org/10.5281/zenodo.25792318) and [dense-input-time sparsification](https://doi.org/10.5281/zenodo.25802633) concern monadically stable structures of fixed arity. The latter gives constant delay after $N^{2+o(1)}$ preprocessing on binary inputs, where $N=n+2$. The [FO+MOD companion](https://doi.org/10.5281/zenodo.25807677) extends the ordinary FO algorithm to modular quantification.

## Reproducibility

The LaTeX manuscript has an inline bibliography. The finite checks require Python 3.9 or later, the standard library and enabled assertions.

```sh
OMP_NUM_THREADS=1 python3 -I -B -W error verify.py
```

All seven suites should pass. The last line is `PASS finite comparisons only`. Selected counters measure comparisons or branch visits and can share inputs.

| Comparison | Count |
| --- | ---: |
| Packed row counts against scalar counts | 206,304 |
| Occurrence flags | 206,304 |
| Lifted singleton records | 4,231 |
| Old and new prefix record lookups | 5,208 |
| Connected tuple count tables | 855 |
| FO query evaluations | 307 |
| Single-coordinate count vectors against exhaustive evaluation | 631 |
| Non-base iterator comparisons, including one empty request | 4,511 |
| Base iterator comparisons, including two empty requests | 810 |

Transfer tests include all 74 labeled graphs on two through four vertices. Direct records recompute distances and quantify over the vertices using the same tags. Query evaluation on the original matrix independently checks counts, output sets and multiplicities. Other cases exercise strict coarsenings, discarded products, productive groups and recursive calls on pieces.

The code uses explicit chains, dense matrices, literal sets and exhaustive checks. Some tests use smaller groups or tighter splitting thresholds. Iterator calls build options on demand and materialize their results. The packed sums and splits are checked separately. The program does not implement the full time budget, certify the asymptotic bounds, carry out proof search or prove the hardness results.

## Changes in 1.0.1

- The enumeration converse now states the computable delay requirement explicitly and explains what fails without it.
- The manuscript identifies the earlier type, flip, counting and enumeration results. It derives the finite tuple formulation from two-vertex tests and bounds separated records explicitly.
- A joint trace estimate, a single trace guess and bit-parallel row updates sharpen the previous near-quadratic bound to quadratic word time. Section 7 derives counts grouped by any one coordinate. Section 8 explains how to start enumeration at a supplied prefix.
- The checker uses true infinity, tests the entire shortcut length, handles missing indices at every stage and checks the packed arithmetic against scalar counts.
