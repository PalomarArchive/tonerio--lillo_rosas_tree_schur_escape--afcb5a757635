# Schur tests for the record function of a rooted forest

A connected tree can pass every Schur test of Durfee size at most two and still have a negative coefficient. In contrast, **on brooms it suffices to test partitions whose second part is at most two**. We give an exact all-order classification of brooms, an obstruction for long stems over arbitrary forests, and a classification of repairs by isolated vertices for brooms with a two-vertex stem.

The question is [Adrián Lillo and Mercedes Rosas, *Record partitions determine rooted forests: a Hopf-algebraic approach*](https://arxiv.org/abs/2612.18870v1), **Final comments (c)**. It asks for a characterization of Schur positivity, not the sufficiency of a specific window. The results here are partial answers, not a classification of all forests. Conjecture 6.9, concerning reconstruction from first moments, is a different question.

## The tree and the two windows

Let $P_j$ be a path on $j$ vertices rooted at an end. Write $G(F)$ for grafting a new root above the components of an unordered forest, and $+$ for disjoint union. Set

$$T=G(17P_1+G(2P_1+P_4)),\qquad c_\lambda=[s_\lambda]R(T).$$

For partitions of 25, with absent parts taken as zero:

| Window | Number of shapes | Minimum | Attained at |
|---|---:|---:|---|
| $\lambda_2\le 2$ | 157 | $12517/10094700$ | $(2,1^{23})$ |
| $\lambda_3\le 2$ | 597 | $12517/10094700$ | $(2,1^{23})$ |

The second window contains all hooks, all two-row and all two-column diagrams. The first is a **second-part bound**, not a bound on the number of rows. Yet

$$c_{(3^4,2^3,1^7)}=-\frac{35680876673}{181704600}<0.$$

These are coefficients of the normalized record function, not of $25!R(T)$. The universal inequalities and the counts are proved separately.

## Structural results

Write $B(m,k)=G^m(kP_1)$ for $m\ge1$, counting the vertex bearing the leaves on the stem.

* **Brooms.** $R(B(m,k))$ is Schur-positive if and only if $k\le1$, or $m=1$, or $m=2$ and $k$ is even with $k\ge8$. In the excluded cases, a negative shape is $(m,1^k)$ for odd $k$ and $(m,2,1^{k-2})$ for even $k$.
* **Long stems.** Every nonzero coefficient of $R(G^m(F))$ has first row at least $m$. If $0<k=|F|\le m$, the coefficient at $(m,k)$ is zero for a single component of $F$, and at most $-1/(m+k)$ for two or more components.
* **Isolated vertices.** Adjoining one preserves Schur positivity. For $B(2,k)+rP_1$ the minimum successful $r$ is given below. For every $m\ge2$ and odd $k\ge3$, the hook $(m,1^{k+r})$ stays negative for every $r$.

| $k$ for $B(2,k)$ | Minimum number of isolated vertices |
|---|---:|
| $0,1$ or even $k\ge8$ | 0 |
| $2,6$ | 1 |
| $4$ | 3 |
| odd $k\ge3$ | No repair |

All forests of order at most three are Schur-positive. The planted fork $B(2,2)$ passes all hooks but has coefficient $-1/4$ at $(2,2)$. The one-vertex repair is thus a strict example.

## Formal statements and proof

[Challenge.lean](Challenge.lean) imports only Mathlib and includes the definitions. Its theorem bodies are the Comparator statement placeholders. [Solution.lean](Solution.lean) imports the proof library, **not** the challenge. [comparator.json](comparator.json) lists all 26 compared declarations, in namespace `Bonsai`.

| Declarations | Content |
|---|---|
| `pruning_recursion`, `integral_law`, `power_sum_recursion`, `character_class`, `height_invariant`, `multiplicative` | Vertex multiplicities, normalization, commutativity, independence of height bound, disjoint union |
| `connected_tree`, `window_sizes`, `second_part`, `durfee_two`, `sharp_bound`, `negative_coefficient`, `escape` | The connected example, both windows and the separated sign |
| `border_strip`, `path_spectrum`, `isolated_vertex` | Murnaghan–Nakayama from the determinant, paths and one-box Pieri |
| `broom_criterion`, `broom_obstruction`, `broom_window`, `stem_support`, `long_stem` | All stems and all broom parameters |
| `small_forests`, `hook_calibration`, `repaired_fork`, `padding_criterion`, `persistent_hook` | Calibration, exact padding thresholds and non-repair |

`R F` is the expectation functional on power-sum words, obtained by pruning at the largest label. `powerSum F p` evaluates the commuting variables at any rational sequence. `schur F l` tests the **same law** against the Frobenius character given by the Giambelli determinant with Jacobi–Trudi hook entries. No spectrum or branching identity is an input. [PROOF.md](PROOF.md) gives the mathematical dictionary, the extraction algorithm, and the proofs of the classifications.

## Reproduction

Lean `4.36.0`; Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842` (release `v4.36.0`). With the toolchain installed, from the repository root:

```sh
export LEAN_NUM_THREADS=2
lake exe cache get
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker -v Solution
lake env leanchecker --fresh -v Solution
lake comparator
scripts/verify-comparator.sh
lake comparator --paranoid
```

The cache command is optional when dependencies are already built. The audit covers the declarations of all proof modules, including private ones. The `--fresh` run also replays the imported environment. The axiom allowlist is `propext`, `Classical.choice`, `Quot.sound`. The script adds NanoDa and con-ron to the default Lean kernel. The paranoid command runs all bundled checkers. On systems without usable Bubblewrap, append `--inadvisably-no-sandbox` to each Comparator command **only for a checkout you trust**. This is local replay, not sandboxed validation.

An independent exact check uses only Python 3.9+:

```sh
python3 -B scripts/crosscheck.py --self-test --tsv coefficients.tsv
```

It compares direct labeling with pruning through order six, reproduces the paper's order-ten counts (169 of 1,842 forests, 3 of 719 trees), and checks the families in finite ranges. Using ordinary alternants, it recovers 253 power-sum terms and all 1,958 Schur coefficients of $T$, including 92 negatives. The optional TSV stores the integers $25!c_\lambda$; its SHA-256 is `4d10bdafb8b259105b73452ebbecce852e07fcb5dc92dbdfff7689947b000415`. No script output is read by Lean.

## External census, not a formal minimality claim

A separate exhaustive search of unlabeled rooted trees through order 26 reported the following nonnegative-test counts. The hook stage uses a canonical multiset traversal, sign bounds and exact rechecks; the final stage expands the surviving trees. The large total counts trees covered by the traversal, **not** individual full Schur expansions.

| Orders | Trees | Hooks | Second part at most two | All shapes |
|---|---:|---:|---:|---:|
| 1–24 | 1,164,532,226 | 953 | 128 | 128 |
| 25 | 2,067,174,645 | 2,073 | 31 | 30 |
| 26 | 5,759,636,510 | 5 | 3 | 3 |
| Total | 8,991,343,381 | 3,031 | 162 | 161 |

Two runs with different initial degree bounds (6 and untruncated) produced identical records for all 3,031 hook survivors. The search code is outside this repository. The table describes the Schur tests above, distinct from the paper's invariant census. We draw no conclusion about minimality or uniqueness from these external counts.
