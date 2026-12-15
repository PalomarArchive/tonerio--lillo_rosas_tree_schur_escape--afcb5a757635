# Schur tests for the record function of a rooted forest

A tree on 25 vertices has a negative Schur coefficient even though every
coefficient indexed by a partition of Durfee size at most two is strictly
positive. **Adding any number of isolated vertices preserves this gap.**
Even adding an arbitrary rooted forest cannot make the record function
of this tree Schur-positive.

[Lillo and Rosas](https://arxiv.org/abs/2612.18870v1) ask for a characterization
of Schur positivity in Final comments (c). We classify brooms and give
obstructions for more general forests. The restricted tests below are
our questions. The paper makes no sufficiency claim for them, and the
classification of arbitrary forests remains open here.

## A connected witness and an infinite family

Let $P_j$ be a path on $j$ vertices rooted at an end, $G$ graft a new root,
and $+$ denote disjoint union. Write $c_\lambda(F)=[s_\lambda]R(F)$ for the
coefficient in the record function averaged over all bijective labelings. Set

$$T_L=G(LP_1+G(2P_1+P_4)), \qquad T=T_{17}.$$

The Lean names are `branchTree L` and `T25`. For partitions of 25 the following
minima are attained, with absent parts treated as zero.

| Window | Number of shapes | Minimum | Attained at |
|---|---:|---:|---|
| $\lambda_2\le 2$ | 157 | $12517/10094700$ | $(2,1^{23})$ |
| $\lambda_3\le 2$ | 597 | $12517/10094700$ | $(2,1^{23})$ |

The second window is exactly the Durfee test. It includes all two-row and
two-column shapes. Outside it we have

$$c_{(3^4,2^3,1^7)}(T)=-\frac{35680876673}{181704600}.$$

* **Isolated padding.** For every $r\ge0$, `gap_forever` gives the lower bound
  $12517/10094700$ on the Durfee window of $T+rP_1$ and a negative coefficient
  with $\lambda_3\ge3$ and $\lambda_1\le4$. The witness can depend on $r$.
  Sharpness is asserted only at $r=0$.
* **Arbitrary partners.** For every $L\ge1$ and every forest $F$,
  $R(T_L+F)$ fails Schur positivity. Theorems `infinite_blockers` and
  `permanent_family` give this in multiset and vertex language. The
  parameter $k$ raises the common height bound from $6$ to $6+k$.
  The proof makes no assumption on the signs of $R(F)$.
* **Width.** For every $L\ge1$ and $r\ge0$, `negative_four` locates a
  negative coefficient of $T_L+rP_1$ among shapes of width at most four.
  The positive window above concerns $L=17$.

## From vertex labels to Schur coefficients

A record beats every strict ancestor in the labeling. Cut the parent edge
above each non-root record. The function `edgeWord` reads the component sizes
in decreasing order of the record labels. The theorem `edge_expectation`
identifies the average of **any** rational test of this word with the
pruning functional `R`.

The theorem `dictionary` combines three facts. Every finite forest order on
a linearly ordered vertex set admits a multiset realization. Every realization
identifies literal Schur positivity with the recursive test. Conversely, each
multiset forest admits a relation on $\{0,\ldots,n-1\}$ with the edge-cut law,
a row Jacobi–Trudi expansion and unique coefficients on partitions of $n$.

The [complete-generator proof](Record/Schur/Expansion.lean) works in a free
polynomial ring on $h_1,h_2,\ldots$. The [power-sum proof](Record/JacobiTrudi.lean)
independently computes the same coefficients by pairing the normalized word
inventory with the entire row determinant. Its Hall weight is
$z_\mu=\prod_k k^{m_k}m_k!$. See [PROOF.md](PROOF.md) for both derivations.

## More obstructions

* `no_mask` orders hooks by increasing first row. If the first nonzero
  hook coefficient is negative, every disjoint union with that forest fails Schur positivity.
* `long_arm_blocker` applies to $G^{s+1}(G^{r+1}(A)+G(B))$ when
  $r+1\ge s+1+|G(B)|$. The forest $A$ beyond the long arm is arbitrary, and no disjoint partner restores positivity.
* For $d\ge3$, let $C_d=G(P_d+P_{d+1}+P_1)$. Theorem `balanced_family`
  rules out positivity for every realization of $G(LP_1+C_d)+F$ for every
  partner $F$ and all $L\ge L_0(d)$. **The threshold is existential.**
  This result gives no numerical cutoff or positive window.

## Brooms and stems

Write $B(m,k)=G^m(kP_1)$ for $m\ge1$, counting the vertex bearing the leaves on the stem.

* **Brooms.** $R(B(m,k))$ is Schur-positive if and only if $k\le1$, or $m=1$, or $m=2$ and $k$ is even with $k\ge8$. In the excluded cases, a negative shape is $(m,1^k)$ for odd $k$ and $(m,2,1^{k-2})$ for even $k$.
* **Long stems.** Every nonzero coefficient of $R(G^m(F))$ has first row at least $m$. If $0<k=|F|\le m$, the coefficient at $(m,k)$ is zero for a single component of $F$, and at most $-1/(m+k)$ for two or more components.
* **Isolated vertices.** Adjoining one preserves Schur positivity. For $B(2,k)+rP_1$ the table gives the minimum successful $r$. For every $m\ge2$ and odd $k\ge3$, the hook $(m,1^{k+r})$ stays negative for every $r$.

| $k$ for $B(2,k)$ | Minimum number of isolated vertices |
|---|---:|
| $0,1$ or even $k\ge8$ | 0 |
| $2,6$ | 1 |
| $4$ | 3 |
| odd $k\ge3$ | No repair |

All forests of order at most three are Schur-positive. The planted fork $B(2,2)$ passes all hooks but has coefficient $-1/4$ at $(2,2)$. Adding a single isolated vertex makes this fork Schur-positive.

## Reproduction

[Challenge.lean](Challenge.lean) imports only Mathlib. Its definitions are
complete and the theorem bodies are statement placeholders. [Solution.lean](Solution.lean)
imports [Record](Record.lean) and proves all 42 statements in
[comparator.json](comparator.json). The namespace is `Bonsai`.

Use Lean 4.36.0 and the pinned Mathlib release
`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`. The cache step is optional
when dependencies are already built.

```sh
export LEAN_NUM_THREADS=4
lake exe cache get
lake --wfail build
lake env lean scripts/Audit.lean
lake env leanchecker --fresh -v Solution
lake comparator --paranoid
```

The audit covers private declarations as well as public ones. The permitted
axioms are `propext`, `Classical.choice` and `Quot.sound`. Comparator runs
all bundled checkers with `--paranoid`. On a trusted local checkout without
Bubblewrap, appending `--inadvisably-no-sandbox` disables process isolation.

## External census, not a formal claim

An optional exact calculation compares direct labelings with pruning through
order six and recomputes the spectrum of $T$ using alternants.

```sh
python3 -B scripts/crosscheck.py --self-test --tsv coefficients.tsv
```

A separate traversal of unlabeled rooted trees reported the following
counts of trees passing each nonnegativity test. The full-spectrum step
was applied only to survivors. Lean uses neither search as a premise.

| Orders | Trees | Hooks | Second part at most two | All shapes |
|---|---:|---:|---:|---:|
| 1–24 | 1,164,532,226 | 953 | 128 | 128 |
| 25 | 2,067,174,645 | 2,073 | 31 | 30 |
| 26 | 5,759,636,510 | 5 | 3 | 3 |
| Total | 8,991,343,381 | 3,031 | 162 | 161 |

The traversal code is external. We draw no minimality or uniqueness
conclusion from these counts.
