"""Lift in one step from an exceptional cover. Test on explicit set systems."""
from collections import Counter
from itertools import combinations
from basics import faces, key, need, original_check, subsets
from transfer import plan


def lift(link, core, outside):
    as_edges = {faces(row): row for row in link}
    p, c = plan(frozenset(as_edges))
    initial = {as_edges[e] for e in p}
    paid = {f | core for f in c} | {u | (core - {x}) for u in initial for x in core}
    packed = {u | core for u in initial}
    whole = {u | core for u in link}
    original_check(whole, packed, paid)
    for t in outside:
        need(not core <= t, "bad outside test")
        if any(len(t-u) == 1 for u in packed):
            need(any(f <= t for f in paid), "missed outside contact")
    return len(paid), len(packed)


def trials():
    total, contacts = 0, 0
    for k in (2, 3):
        points = frozenset(range(5))
        all_rows = frozenset(map(frozenset, combinations(points, k)))
        for s in (1, 2):
            core = frozenset(range(5, 5+s))
            outside = [frozenset(t) for t in combinations(points | core, k+s)
                       if not core.issubset(t)]
            for family in subsets(all_rows):
                if family:
                    deg = Counter(f for u in family for f in faces(u))
                    if any(min(deg[f] for f in faces(u)) > 2 for u in family):
                        continue
                    lift(family, core, outside)
                    total += 1
                    contacts += len(outside)
    print(f"{total} lifted link tests, {contacts} outside rows checked")


def example():
    triples = [frozenset([0, 1, 2]), frozenset([0, 1, 3]), frozenset([0, 2, 4])]
    for f in ([0, 3], [1, 3], [0, 4], [2, 4]):
        for _ in range(2):
            triples.append(frozenset(f + [len(triples) + 2]))
    deg = Counter(f for u in triples for f in faces(u))
    low = lambda u: [f for f in faces(u) if deg[f] <= 2]
    need(all(low(t) for t in triples), "row with no light face")
    need(all(len(low(t)) == 1 and low(t)[0] <= triples[0] for t in triples[1:3]),
         "shared target lost")
    working = set(triples[1:3])
    for u in sorted(triples, key=key):
        if all(len(t & u) < 2 for t in working):
            working.add(u)
    best = max(len(p) for p in subsets(triples)
               if all(len(a & b) < 2 for a, b in combinations(p, 2)))
    print("two forced senders, maximal packing", len(working), "maximum", best)
    price, size = lift(frozenset(triples), frozenset([13]), [])
    print("eleven-triple link lifted using", size, "rows and", price, "faces")


def subdivisions():
    """Two subdivisions of every edge of a complete graph."""
    for order in range(4, 10):
        paths = []
        for i, (a, b) in enumerate(combinations(range(order), 2)):
            x = order+2*i
            paths.append(tuple(map(frozenset, ((a, x), (x, x+1), (x+1, b)))))
        rows = frozenset(e for path in paths for e in path)
        p, c = plan(rows)
        need(len(c) <= len(p), "wrong subdivision cost")
        if order == 4:
            from basics import independent
            count = 0
            for m in combinations(sorted(rows, key=key), len(paths)+order//2):
                if not independent(m):
                    continue
                count += 1
                need(any(left in m and right in m for left, _, right in paths),
                     "maximum with no double")
            need(count == 3, "unexpected maximum matching count")
            print("K4 subdivision: all", count, "maxima force shared partners")
    print("double subdivisions of K4 through K9 checked")
