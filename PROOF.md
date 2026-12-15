# From pruning to the sign of a Schur coefficient

## 1. Normalization and the character test

A tree is specified by the multiset of its children. The type `Forest h` admits all forests of height at most $h$, including the empty forest; increasing the bound preserves the order and the whole record distribution ([Height](Record/Height.lean)). The component and vertex multiplicities are different: `cuts` first selects one **occurrence** of a component, then cuts its root or recurses inside that occurrence. The output has one entry per vertex.

In Lillo and Rosas, v1, §§2–3, a bijective labeling makes a vertex a record exactly when its label exceeds every strict ancestor's. Cutting the edge above each non-root record gives the blocks of the record partition. Section 6 lets the variables commute and divides the sum over labelings by $n!$, where $n=|F|$. Each labeling thus contributes $p_\mu/n!$ for its block sizes $\mu$.

The maximum label lies at a uniform vertex $v$. No descendant can be a record below it, so its block is the whole descendant subtree $D_v$, including $v$. Removing it leaves every other vertex's ancestors intact. Conditional on $v$, each relative order on the remaining vertices occurs $(n-1)!/(n-|D_v|)!$ times. Induction therefore gives the law of block sizes in decreasing order of block maxima, even with repeated isomorphic components. The commutative specialization gives

$$R(\varnothing)=1,\qquad nR(F)=\sum_v p_{|D_v|}R(F\setminus D_v).$$

In Lean, `R F f` integrates $f$ against the resulting law of the word of cut sizes. In particular the product of the corresponding power sums is one test, and an irreducible character is another. The unnormalized version $A=n!R$ has integer multiplicities: a size-$k$ cut has weight $(n-1)!/(n-k)!$ on the smaller inventory. [Pruning](Record/Pruning.lean) proves the mass, support and integral identities. [Union](Record/Union.lean) proves the product law for any permutation-invariant test, by splitting the first pruning between the two forests.

Here is the symmetric-function convention behind `character`. Use the Hall inner product, with the Schur functions orthonormal and $\langle p_\mu,p_\nu\rangle=\delta_{\mu\nu}z_\mu$, $z_\mu=\prod_j j^{m_j}m_j!$ for multiplicities $m_j$. For Frobenius coordinates $(a_1,\ldots,a_d\mid b_1,\ldots,b_d)$, the Giambelli and hook Jacobi–Trudi identities give

$$s_\lambda=\det(s_{(a_i\mid b_j)}),\qquad s_{(a\mid b)}=\sum_{t=0}^a(-1)^t h_{a-t}e_{b+1+t}.$$

The products in a determinant term have a complete slot for each row and an elementary slot for each column. In pairing with $p_\mu$, assign each cycle occurrence to a slot. An elementary assignment of a $k$-cycle contributes $(-1)^{k-1}$; a complete assignment contributes $1$. Indeed the expansions of $h_n,e_n$ have power-sum coefficients $1/z_\nu,\ (-1)^{n-\ell(\nu)}/z_\nu$, respectively. The quotient $z_\mu/\prod z_{\nu_i}$ counts exactly the assignments, including equal-length occurrences. For fixed slot degrees $x_i,y_j$, the signed coefficient selection is thus the ordinary rational determinant

$$\det\left(\mathbf{1}_{x_i\le a_i}\,\mathbf{1}_{y_j=b_j+1+a_i-x_i}\,(-1)^{a_i-x_i}\right)_{ij}.$$

This is `Matrix.det` in `minor`. `distribute` sums over the assignments. In rank zero the empty determinant is one and a nonempty word has no assignments. Thus the empty forest has coefficient one at the empty partition. Hence the test is precisely $\langle p_\mu,s_\lambda\rangle=\chi^\lambda(\mu)$, and its expectation is $[s_\lambda]R(F)$. This uses classical characteristic identities as the **definition** of the character, not a formal construction of symmetric group representations. For the standard identities see I. G. Macdonald, *Symmetric Functions and Hall Polynomials*, 2nd ed., Ch. I, §§2–5, 7.

There is also an internal check on this dictionary. [Moves](Record/Broom/Moves.lean) and [Rule](Record/Broom/Rule.lean) derive the full border-strip recurrence from the determinant. A $k$-cycle can:

1. lower $a_i$ by $k$ if possible;
2. lower $b_j$ by $k$ if possible, with sign $(-1)^{k-1}$;
3. if $a_i+b_j+1=k$, remove the two coordinates, with sign $(-1)^{i+j+b_j}$.

Coordinates remain in their current order; permutations carry their signs. To see the last case, expand along a column with $b_j<k$. The remaining factor, up to sign, is $(-1)^{y_j}[x_i+y_j+k=a_i+b_j+1]$. Contributions assigning a further cycle to the distinguished row or column cancel in pairs. Therefore those slots must stay empty, leaving the stated cofactor. This is the coefficient form of $H(z)E(-z)=1$.

[Symmetry](Record/Broom/Symmetry.lean) proves homogeneity and vanishing at repeated coordinates. [Reconstruct](Record/Reconstruct.lean) realizes any two strictly decreasing nonnegative coordinate lists of the same length: wrap the smaller diagram in the specified outer hook. This justifies quantification over coordinates in both directions. At $k=1$ the three moves are exactly the removable-box rule. The diagonal move can only remove the last diagonal box and has positive sign. This proves one-box Pieri and [closure under isolated vertices](Record/Leaf.lean).

## 2. The connected calculation

Write $S_a=G(aP_1)$ and $U_{abc}=G(aP_1+G(bP_1+P_c))$, omitting $P_0$. Use the same letters for the integral evaluations, with $n=a+b+c+2$. In [Families](Record/Families.lean) we prove, on these multisets,

$$S_a=a!p_{a+1}+a p_1 S_{a-1},$$

$$\begin{aligned} U_{abc}={}&(n-1)!p_n+\frac{(n-1)!}{(a+1)!}p_{b+c+1}S_a\\
 &+p_1(a U_{a-1,b,c}+bU_{a,b-1,c})
 +\sum_{k=1}^c\frac{(n-1)!}{(n-k)!}p_k U_{a,b,c-k}.\end{aligned}$$

Terms with zero multiplicity are omitted. The root, distinguished child, two sets of leaves, and path suffixes account for all vertices. [Table](Record/Table.lean) tabulates $0\le b\le2$, $0\le c\le4$ by induction, for any multiplier implementing $p_k$. The final state is $(17,2,4)$.

For any rank $d$, substitute $p_k=\sum_i X_i^k+(-1)^{k-1}\sum_jY_j^k$. The coefficient at a degree vector is the signed count of the corresponding assignments in §1. To read many coefficients at once substitute powers of $B=2^{152}$ for the slots, using these exponent weights:

| Rank | Complete weights | Elementary weights |
|---|---|---|
| 1 | 1 | 0 |
| 2 | 0, 676 | 1, 26 |
| 3 (specified target only) | 114, 114, 114 | 0, 1, 26 |

For each $k>0$ the specialized power sum is nonnegative, even at even $k$, by the largest complete weight. [Points](Record/Points.lean) proves this and the exactness of the shifts. The signed digits may still be negative. The sum of absolute multiplicities is at most $25!\,6^{25}<B/2$. At a place $B^j$, the lower remainder is therefore strictly smaller in absolute value than $B^j/2$. Round the quotient to nearest, add $B/2$ and reduce modulo $B$. Subtracting the offset gives the true signed digit. [Digits](Record/Digits.lean), [Colour](Record/Colour.lean) and [Radix](Record/Radix.lean) prove the bound, rounding and unpacking, including the implementation that reads a 676-place block first.

At rank two put $(a,c\mid b,d)$ for the coordinates. For $0\le i\le a$, $0\le j\le c$ the two determinant terms use complete degrees $(a-i,c-j)$ and elementary degrees

$$(b+1+i,d+1+j)\quad\text{and}\quad (b+1+j,d+1+i).$$

Take their difference and sum with sign $(-1)^{i+j}$. The last three degrees are digits in base 26, and the first is forced by total degree. [Minors](Record/Minors.lean) proves this evaluation. At rank three the requested diagram has coordinates $(2,1,0\mid13,5,1)$. Any nonzero complete degree kills a row or forces two proportional rows. The six remaining terms have low addresses at most 112; anything with a complete degree has address at least 114. The sign contributed by the hook factors is $(-1)^3$. This reduction is proved in [WidthThree](Record/WidthThree.lean).

[Checks](Record/Checks.lean) reduces the actual arithmetic in the kernel. [Shapes](Record/Shapes.lean) supplies coverage: besides the 25 hooks, $c<a$, $d<b$, $a+b+c+d=23$. Equivalently choose $c,d\ge0$ with $c+d\le10$, then $b=d+1+r$ with $0\le r<22-2c-2d$. This gives 572 more tests. [Inventory](Record/Inventory.lean) independently counts both windows using a duplicate-free enumeration. The lower bound and the negative coefficient before division by $25!$ are respectively

```
     19233242801903370240000
 -3045897421447183489105920000
```

## 3. Stems

[Paths](Record/Broom/Paths.lean) proves $R(P_i)=h_i$ by applying the border-strip rule to the Newton recursion for a path. In rank one the two contributions for a positive leg cancel; in rank two the two choices of deleted arm cancel; larger ranks cannot reach a row in one move.

Let $T=G^m(F)$, $m>0$, $k=|F|$, $n=m+k$. The $m$ stem cuts contribute $S=\sum_{i<m}p_{n-i}h_i$ to $nR(T)$. Its coefficient on a row is $m$. On a nonrow $(a,b,1^c)$ the coefficient is

$$\varepsilon_m=(-1)^{c+1}[b\le m\le a];$$

all other coefficients vanish. Indeed in rank two the surviving terms after the diagonal move give a difference of two indicators, one for each arm. In rank one the same formula is truncated at the length of the row. The remaining cuts preserve the stem, so induction gives first row at least $m$.

For $k\le m$ write $E(F)=[s_{(m,k)}]R(T)$, omitting a zero second part. A strip reaching this boundary from a smaller tree with the same stem cannot touch the first row. Hence

$$E(\varnothing)=1,\qquad nE(F)=-1+\sum_v E(F\setminus D_v)\quad(k>0).$$

For a single component the whole cut cancels $-1$ and every proper remainder is connected. For multiple components no cut can leave the empty forest, so every summand is nonpositive by induction. See [Support](Record/Broom/Support.lean), [Tail](Record/Broom/Tail.lean) and [LongStem](Record/Broom/LongStem.lean).

## 4. Brooms and repairs

For a broom $B(m,k)=G^m(kP_1)$ the stem includes the vertex bearing the leaves, so the order is $m+k$. All $k$ leaf cuts agree. Set $d_k=\binom{m+k-1}{k}$ and $C_\lambda(k)=m\binom{m+k}k c_\lambda(B(m,k))$. By the stem calculation and one-box Pieri,

$$C_\lambda(k)=\sum_{\mu\lessdot\lambda}C_\mu(k-1)+d_k\varepsilon_m(\lambda),$$

where the sum is empty for $k=0$ and $\varepsilon_m=m$ on a row. This is [Transfer](Record/Broom/Transfer.lean), not a recurrence assumed of an unspecified spectrum.

For $m\ge2$ let $H_k=C_{(m,1^k)}$, $J_k=C_{(m,2,1^{k-2})}$. Then $H_0=m$, $J_1=0$ by convention, and

$$H_k=H_{k-1}+(-1)^k d_k,\qquad J_k=J_{k-1}+H_{k-1}-(-1)^k d_k\quad(k\ge2\text{ for }J).$$

The odd hooks beyond $H_1=0$ are negative. Convexity of the Pascal diagonal gives $H_{2r}+H_{2r+1}\le m$. For $m\ge3$, the two-step change in even $J_k$ is at most $m-(d_{k+2}-d_{k+1})\le0$, starting at $-d_2$. For $m=2$, $J_{2r}=r-4$ for $r\ge1$, producing the threshold eight. [Edges](Record/Broom/Edges.lean) proves these bounds.

For stars ($m=1$) only hooks can have a nonrow charge, and each even leg has at least one unit for the next odd leg. For $m=2$ write $H(a,b),J(a,b)$ for the scores at $(a,1^b),(a,2,1^b)$, now indexing by actual row length. The first columns of the transfer are

| | $b=2r$ | $b=2r+1$ |
|---|---:|---:|
| $H(2,b)$ | $r+2$ | $-r$ |
| $H(3,b)$ | $4r+6$ | $r+3$ |
| $J(2,b)$ | $r-3$ | $4r+4$ |

For $a\ge4$, $H(a,b)\ge a+b+1$. This pays for all negative elbow charges beyond the first columns. [Columns](Record/Broom/Columns.lean) proves the inequalities and the small exceptional values.

For the interior, [Barrier](Record/Broom/Barrier.lean) supplies a finite lower function on the coordinates $(a,u\mid b,v)$, supported on $a+b+u+v\le6$. On the elbows it is bounded by the preceding calculations. Off them it is at most the sum over the four one-coordinate predecessors. This inequality need only be checked through sum seven; above that both sides are zero. Induction proves the lower bound, not just its numerical consistency. It is zero whenever $u,v>0$. This last fact protects every rank at least three, since removal of a last diagonal box leaves strictly positive last coordinates. [Cone](Record/Broom/Cone.lean) and [Classification](Record/Broom/Classification.lean) conclude the classification.

Adjoining isolated vertices uses the same transfer **without** the charge. The hook on the minimum row at a fixed stem has a unique contributing predecessor and retains its score, so the odd obstruction persists. On the even layers for stem two each relevant hook supplies at least three units at the first transfer. Propagate the lower function with this contribution and ignore further nonnegative hook contributions. The checks in [Repair](Record/Broom/Repair.lean) prove sufficiency at $(k,r)=(2,1),(4,3),(6,1)$; at $(4,2)$ the score at $(4,4)$ is still $-2$ in the normalization of the original broom. Closure under adding an isolated vertex supplies all larger $r$ and rules out earlier repairs. This yields the exact forest criterion, not merely three positive examples.
