#!/usr/bin/env python3
"""Independent finite checks, NOT formal proofs.

Exhaustively checks ConstraintRound's refinement and edge-balance invariants
on all labeled connected simple graphs, all set partitions, and all nonempty
proper sets of class labels, up to --max-n. Also checks random complete runs
of the mathematical InputFrequency algorithm using exact Fraction arithmetic.
The communication primitives here use exact global OR; local scheduling and
the claimed asymptotic bounds are not tested by this program.
"""
import argparse
from fractions import Fraction as Q
from itertools import combinations
import json
from multiprocessing import Pool
import platform
import random
import time


def partitions(n):
    def go(a, largest):
        if len(a) == n:
            yield tuple(a)
        else:
            for v in range(largest + 2):
                yield from go(a + [v], max(largest, v))
    yield from go([0], 0)


def connected(adj):
    seen, todo = 1, 1
    while todo:
        bit = todo & -todo
        todo -= bit
        v = bit.bit_length() - 1
        new = adj[v] & ~seen
        seen |= new
        todo |= new
    return seen == (1 << len(adj)) - 1


def refine(labels, h):
    """Literal retained-old-label / consecutive-fresh-label construction."""
    m = max(labels) + 1
    new = list(labels)
    parent, counts = list(range(m)), [None] * m
    for x in range(m):
        encoded = sorted({h[v] + 2 if labels[v] == x else 1
                          for v in range(len(labels))} - {1})
        assert encoded
        counts[x] = encoded[0] - 2
        for o in encoded[1:]:
            j = len(parent)
            parent.append(x)
            counts.append(o - 2)
            for v in range(len(labels)):
                if labels[v] == x and h[v] + 2 == o:
                    new[v] = j
    return tuple(new), parent, counts


def graph_batch(task):
    n, start, end = task
    edges = list(combinations(range(n), 2))
    bitcounts = [bin(x).count("1") for x in range(1 << n)]
    cases = []
    for labels in partitions(n):
        m = max(labels) + 1
        for subset in range(1, (1 << m) - 1):
            cut = sum(1 << v for v in range(n) if subset >> labels[v] & 1)
            cases.append((labels, subset, cut))
    graphs, checks = 0, 0
    for mask in range(start, end):
        adj = [0] * n
        for i, (u, v) in enumerate(edges):
            if mask >> i & 1:
                adj[u] |= 1 << v
                adj[v] |= 1 << u
        if not connected(adj):
            continue
        graphs += 1
        opposite = {}
        for cut in range(1, (1 << n) - 1):
            h = tuple(bitcounts[adj[v] & (~cut if cut >> v & 1 else cut)]
                      for v in range(n))
            opposite[cut] = h
            assert sum(h[v] for v in range(n) if cut >> v & 1) == \
                   sum(h[v] for v in range(n) if not (cut >> v & 1))
            assert max(h) > 0
        for labels, subset, cut in cases:
            h = opposite[cut]
            new, parent, counts = refine(labels, h)
            mp = len(parent)
            sizes = [new.count(j) for j in range(mp)]
            assert min(sizes) > 0
            assert set(new) == set(range(mp))
            assert len(set(zip(labels, h))) == mp
            assert all(parent[new[v]] == labels[v] and counts[new[v]] == h[v]
                       for v in range(n))
            a = [counts[j] if subset >> parent[j] & 1 else -counts[j]
                 for j in range(mp)]
            assert any(a)
            assert sum(a[j] * sizes[j] for j in range(mp)) == 0
            checks += 1
    return {"n": n, "connected_graphs": graphs, "refinement_cases": checks}


def rref(rows, m):
    a = [list(map(Q, row)) for row in rows]
    pivots, r = [], 0
    for c in range(m):
        pivot = next((i for i in range(r, len(a)) if a[i][c]), None)
        if pivot is None:
            continue
        a[r], a[pivot] = a[pivot], a[r]
        d = a[r][c]
        a[r] = [x / d for x in a[r]]
        for i in range(len(a)):
            if i != r and a[i][c]:
                d = a[i][c]
                a[i] = [x - d * y for x, y in zip(a[i], a[r])]
        pivots.append(c)
        r += 1
        if r == len(a):
            break
    return a[:r], pivots


def first_null_vector(rows, m):
    a, pivots = rref(rows, m)
    f = next(j for j in range(m) if j not in pivots)
    q = [Q(0)] * m
    q[f] = Q(1)
    for i, p in enumerate(pivots):
        q[p] = -a[i][f]
    return q


def random_run(seed):
    rng = random.Random(seed)
    n = rng.randrange(1, 21)
    values = [rng.randrange(1, n + 2) for _ in range(n)]
    unique = sorted(set(values))
    labels = tuple(unique.index(x) for x in values)
    origin = unique[:]
    rows, calls, fresh = [], 0, 0
    while len(rows) < max(labels):
        m = max(labels) + 1
        q = first_null_vector(rows, m)
        S = {j for j in range(m) if q[j] > 0}
        assert 0 < len(S) < m
        adj = [set() for _ in range(n)]
        # A new independently generated connected graph at each test round.
        for v in range(1, n):
            u = rng.randrange(v)
            adj[u].add(v)
            adj[v].add(u)
        for u, v in combinations(range(n), 2):
            if rng.randrange(4) == 0:
                adj[u].add(v)
                adj[v].add(u)
        h = [sum((labels[u] in S) != (labels[v] in S) for u in adj[v])
             for v in range(n)]
        labels, parent, counts = refine(labels, h)
        lifted = [[row[p] for p in parent] for row in rows]
        a = [counts[j] if parent[j] in S else -counts[j]
             for j in range(len(parent))]
        rows = lifted + [a]
        origin = [origin[p] for p in parent]
        fresh += len(parent) - m
        calls += 1
        assert len(rref(rows, len(parent))[1]) == len(rows)
        sizes = [labels.count(j) for j in range(len(parent))]
        assert all(sum(x * c for x, c in zip(row, sizes)) == 0 for row in rows)
        assert calls <= n - 1 and fresh <= n - len(unique)
    y = first_null_vector(rows, max(labels) + 1)
    scale = sum(y)
    y = [x / scale for x in y]
    actual = {x: sum(y[j] for j in range(len(y)) if origin[j] == x) for x in unique}
    assert actual == {x: Q(values.count(x), n) for x in unique}
    return calls


def bit_race_checks():
    checks = 0
    for mask in range(1, 1 << 16):
        initial = [x + 1 for x in range(16) if mask >> x & 1]
        remaining = initial[:]
        b = 0
        while any(x >= 2 ** b for x in initial):
            b += 1
        found = []
        while remaining:
            candidates, y = remaining[:], 0
            for bit in range(b - 1, -1, -1):
                if any(x >> bit & 1 for x in candidates):
                    y |= 1 << bit
                    candidates = [x for x in candidates if x >> bit & 1]
            assert candidates and all(x == y for x in candidates)
            found.append(y)
            remaining = [x for x in remaining if x not in candidates]
        assert found == sorted(initial, reverse=True)
        checks += 1
    return checks


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--max-n", type=int, default=6)
    ap.add_argument("--processes", type=int, default=32)
    ap.add_argument("--random-runs", type=int, default=2000)
    args = ap.parse_args()
    start = time.monotonic()
    tasks = []
    for n in range(2, args.max_n + 1):
        size = 1 << (n * (n - 1) // 2)
        tasks.extend((n, lo, min(lo + 64, size)) for lo in range(0, size, 64))
    totals = {}
    with Pool(args.processes) as pool:
        for result in pool.imap_unordered(graph_batch, tasks):
            n = result.pop("n")
            total = totals.setdefault(n, {"connected_graphs": 0, "refinement_cases": 0})
            for k, v in result.items():
                total[k] += v
        calls = sum(pool.imap_unordered(random_run, range(args.random_runs), chunksize=10))
    report = {
        "status": "passed", "warning": "Finite testing is not a general proof.",
        "host": platform.node(), "python": platform.python_version(),
        "parameters": vars(args), "exhaustive_by_n": totals,
        "bit_race_input_sets": bit_race_checks(),
        "random_complete_frequency_runs": args.random_runs,
        "random_constraint_rounds": calls,
        "elapsed_seconds": round(time.monotonic() - start, 3),
    }
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
