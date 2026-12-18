"""Small independent checkers for cover and matching witnesses."""
from itertools import combinations


class Invalid(ValueError):
    """The stated hypothesis or the submitted witness is wrong."""


def need(test, message):
    if not test:
        raise Invalid(message)


def key(row):
    if isinstance(row, int):
        return row
    return tuple(sorted(key(x) for x in row))


def subsets(seq):
    items = sorted(seq, key=key)
    for n in range(len(items) + 1):
        for part in combinations(items, n):
            yield frozenset(part)


def independent(matching):
    return len(set().union(*matching)) == sum(map(len, matching))


def valid(family, packing, cover, prices=None, budgets=None, gap=0, full=False):
    """Check all rows and recompute the inequality. No pairing is used here."""
    need(packing <= family, "packing outside family")
    need(independent(packing), "overlap in packing")
    need(cover <= set().union(*family), "payment outside support")
    need(all(row & cover for row in (family if full else family - packing)),
         "unpaid row")
    cost = sum(prices[x] if prices is not None else 1 for x in cover)
    fund = sum(budgets[row] if budgets is not None else len(row)-1 for row in packing)
    need(cost <= fund + gap, "over budget")


def exact(family, prices, budgets):
    """Exhaustive costs for tiny arbitrary hypergraphs."""
    best = max(sum(budgets[e] for e in p) for p in subsets(family) if independent(p))
    points = set().union(*family)
    cover = min(sum(prices[x] for x in s) for s in subsets(points)
                if all(e & s for e in family))
    return cover - best


def faces(row):
    return frozenset(row - {x} for x in row)


def original_check(family, packing, cover):
    """Independent incidence test in the original set system."""
    need(packing <= family, "foreign lifted row")
    k = len(next(iter(family)))
    need(all(len(v) == k for v in family), "wrong row size")
    need(all(len(a) == k-1 for a in cover), "wrong face size")
    need(all(len(a & b) < k-1 for a, b in combinations(packing, 2)), "common face")
    need(all(any(b <= a for b in cover) for a in family), "uncovered lift")
    need(len(cover) <= (k-1)*len(packing), "overspent lift")
