"""Run the constructive test and independent checks with integer prices."""
from collections import Counter
from itertools import combinations
from basics import Invalid, exact, need, subsets, valid, original_check
from construct import example, trials, subdivisions
from transfer import partition, plan


def uniform():
    count = Counter()
    for k in (2, 3):
        all_rows = frozenset(map(frozenset, combinations(range(5), k)))
        for f in subsets(all_rows):
            deg = Counter(x for e in f for x in e)
            if any(min(deg[x] for x in e) > 2 for e in f):
                continue
            count[k] += 1
            p, c = plan(f, stats=count)
            valid(f, p, c)
            if any(not (e & c) for e in f):
                count["true exceptions"] += 1
    print("one light vertex per edge,", count[2], "graphs and", count[3], "triple systems")
    print("strictly needed exemptions in the returned covers:", count["true exceptions"])
    print("phases", count["phases"], "switches", count["switches"],
          "primary gains", count["first"], "secondary gains", count["second"])


def mixed():
    profile = Counter()
    memo = {}
    rows = {frozenset(t) for k in (2, 3, 4) for t in combinations(range(4), k)}
    for f in subsets(rows):
        prices = {0: 2, 1: 1, 2: 3, 3: 1}
        funds = {e: sum(prices[x] for x in e) - (2 if len(e) < 4 else 3) for e in f}
        _, mark = partition(f, prices, funds)
        dark = f - mark.keys()
        # Prices and per-edge budgets on a subfamily do not depend on its ambient family.
        for g in subsets(dark):
            if g not in memo:
                memo[g] = exact(g, prices, funds)
        gap = max(memo[g] for g in subsets(dark))
        p, c = plan(f, prices, funds, gap, profile)
        valid(f, p, c, prices, funds, gap)
        profile["positive"] += gap > 0
        profile["all"] += 1
    print(profile["all"], "nonuniform weighted inputs, positive deficits", profile["positive"])
    print("exact calls on residual core", profile["core calls"])


def negative():
    a, b, d = (frozenset(x) for x in ((0, 1), (0, 2), (1, 2)))
    e = frozenset([1, 3])
    f = frozenset([a, b, d])
    tests = [
        ("foreign row", lambda: valid(f, {e}, {1})),
        ("overlap", lambda: valid(f, {a, b}, {1})),
        ("missing payment", lambda: valid(f, {a}, set())),
        ("full cover confusion", lambda: valid(f, {a}, {2}, full=True)),
        ("unsupported", lambda: valid(f, {a}, {3})),
        ("cost", lambda: valid(f, {a}, {1, 2})),
        ("bad price", lambda: plan(f, {0: 1, 1: 1, 2: -1})),
        ("bad budget", lambda: plan(f, budgets={a: 1, b: -1, d: 1})),
        ("short", lambda: plan({frozenset([0])})),
        ("zero allowance", lambda: plan(f, budgets={a: 0, b: 0, d: 0})),
        ("wrong size", lambda: original_check(f, {a}, {d})),
        ("missed lift", lambda: original_check(f, {a}, {frozenset([0])})),
        ("lift overlap", lambda: original_check(f, {a, b}, {frozenset([0])})),
        ("lift budget", lambda: original_check(f, {a}, {frozenset([0]), frozenset([1])})),
        ("wrong input", lambda: original_check(f, {e}, {frozenset([1])})),
    ]
    for name, run in tests:
        try:
            run()
        except Invalid:
            continue
        raise AssertionError(name)
    print(len(tests), "negative controls rejected")


if __name__ == "__main__":
    uniform()
    mixed()
    trials()
    example()
    subdivisions()
    negative()
