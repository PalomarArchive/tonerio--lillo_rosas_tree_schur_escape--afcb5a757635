#!/usr/bin/env python3
"""Optional exact cross-check. No input tables, no dependencies outside Python 3.9+.

A tree is its sorted tuple of children. A forest is a sorted tuple of trees.
In the Schur step we use ordinary alternants, not the packed Giambelli proof.
All stored coefficients are multiplied by the factorial of the order.
"""

import argparse
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import permutations
from math import factorial


def root(f):
    return (tuple(sorted(f)),)


def stem(f, m):
    for _ in range(m):
        f = root(f)
    return f


def leaves(k):
    return ((),) * k


@cache
def order(f):
    return sum(order(t) + 1 for t in f)


@cache
def forests(n):
    if n == 0:
        return ((),)
    # The first component is unique even if it occurs repeatedly.
    return tuple((t,) + r for j in range(n) for t in forests(j)
                 for r in forests(n - 1 - j) if not r or t <= r[0])


@cache
def prunes(f):
    out = Counter()
    for i, t in enumerate(f):
        rest = f[:i] + f[i+1:]
        out[order(t) + 1, rest] += 1
        for (k, u), copies in prunes(t).items():
            out[k, tuple(sorted(rest + (u,)))] += copies
    assert sum(out.values()) == order(f)
    return out


@cache
def law(f):
    if not f:
        return {(): 1}
    n = order(f)
    out = Counter()
    for (k, r), copies in prunes(f).items():
        assert 1 <= k <= n and order(r) == n-k
        factor = copies * (factorial(n-1) // factorial(n-k))
        for mu, c in law(r).items():
            out[tuple(sorted((k,) + mu, reverse=True))] += factor * c
    assert sum(out.values()) == factorial(n)
    return out


def by_labels(f):
    """Literal random-label definition, independent of pruning."""
    out = Counter()
    for labels in permutations(range(order(f))):
        ranks = iter(labels)
        blocks = Counter()

        def visit(children, current):
            for child in children:
                record = max(current, next(ranks))
                blocks[record] += 1
                visit(child, record)

        visit(f, -1)
        out[tuple(sorted(blocks.values(), reverse=True))] += 1
    return out


@cache
def jumps(lam, k):
    """Multiply the alternant at lambda+delta by p_k.

    Raise a single exponent; a collision gives zero and reordering gives its
    sign. At most k new rows can be added, so k trailing zeros suffice.
    """
    x = lam + (0,) * k
    e = tuple(a - i for i, a in enumerate(x))  # omit the uniform shift
    out = []
    for i, t in enumerate(e):
        if t + k in e:
            continue
        j = i
        while j and e[j-1] < t + k:
            j -= 1
        y = (x[:j] + (t+k+j,) + tuple(a+1 for a in x[j:i]) + x[i+1:])
        out.append((tuple(a for a in y if a), (-1)**(i-j)))
    return out


@cache
def expand(mu):
    if not mu:
        return {(): 1}
    out = Counter()
    for lam, c in expand(mu[1:]).items():
        if c:
            for nu, sign in jumps(lam, mu[0]):
                out[nu] += sign * c
    return out


@cache
def spectrum(f):
    out = Counter()
    for mu, coeff in law(f).items():
        for lam, char in expand(mu).items():
            out[lam] += coeff * char
    if f:
        assert out[order(f),] == factorial(order(f))
    return out


def positive(f):
    return min(spectrum(f).values()) >= 0


def check_small():
    # Generate at the level of multisets, not plane embeddings.
    labels = 0
    for n in range(11):
        items = forests(n)
        assert len(items) == len(set(items))
        if n <= 6:
            for f in items:
                assert by_labels(f) == law(f)
                labels += factorial(n)
        if n <= 3:
            assert all(map(positive, items))
    items = forests(10)
    trees = tuple(f for f in items if len(f) == 1)
    assert (len(items), sum(map(positive, items))) == (1842, 169)
    assert (len(trees), sum(map(positive, trees))) == (719, 3)
    print(f'Labelings through order 6: {labels}; order 10: 169/1842 forests, 3/719 trees')
    fork = stem(leaves(2), 2)
    assert spectrum(fork)[2, 2] == -6 and positive(leaves(1) + fork)
    assert all(v >= 0 for l, v in spectrum(fork).items() if (l + (0,))[1] <= 1)


def check_families():
    tests = Counter()
    for m in range(1, 17):
        for k in range(17-m):
            f = stem(leaves(k), m)
            allowed = k <= 1 or m == 1 or (m == 2 and k % 2 == 0 and k >= 8)
            assert positive(f) == allowed
            tests['brooms'] += 1
            if m != 2:
                continue
            for r in range(17-m-k):
                repairs = {2: 1, 4: 3, 6: 1}
                ok = allowed or (k in repairs and r >= repairs[k])
                assert positive(leaves(r) + f) == ok
                tests['paddings'] += 1
    for k in range(1, 7):
        for forest in forests(k):
            for m in range(k, 13-k):
                v = spectrum(stem(forest, m))[m, k]
                assert (v == 0 if len(forest) == 1 else v <= -factorial(m+k-1))
                tests['long stems'] += 1
    print('Family tests:', dict(tests))


def check_tree(output):
    tree = root(leaves(17) + root(leaves(2) + stem((), 4)))
    fact = factorial(25)
    values = spectrum(tree)
    assert len(law(tree)) == 253
    assert len(values) == 1958 and all(values.values())
    assert sum(v < 0 for v in values.values()) == 92
    target = (3,)*4 + (2,)*3 + (1,)*7
    assert Fraction(values[target], fact) == Fraction(-35680876673, 181704600)
    for j, count in ((1, 157), (2, 597)):
        tests = [(v, l) for l, v in values.items() if (l+(0,0))[j] <= 2]
        val, shape = min(tests)
        assert len(tests) == count and shape == (2,)+(1,)*23
        assert Fraction(val, fact) == Fraction(12517, 10094700)
        print(f'Part {j+1} <= 2: {count}; minimum {Fraction(val, fact)}')
    print(f'Order 25: {len(values)} shapes, 92 negative; witness {Fraction(values[target], fact)}')
    if output:
        with open(output, 'w', encoding='utf-8') as f:
            f.write('lambda\tn_factorial_c\tthin\tdurfee_le_2\n')
            for l, v in sorted(values.items(), reverse=True):
                a, b = (int((l+(0,0))[i] <= 2) for i in (1, 2))
                f.write(f'{list(l)}\t{v}\t{a}\t{b}\n')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--self-test', action='store_true', help='run the full checks (default)')
    parser.add_argument('--tsv', metavar='FILE', help='also save the full order-25 table')
    args = parser.parse_args()
    if not __debug__:
        parser.error('run without -O; the checks use assertions')
    check_small()
    check_families()
    check_tree(args.tsv)
    print('All checks passed.')


if __name__ == '__main__':
    main()
