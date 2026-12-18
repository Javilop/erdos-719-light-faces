"""Construct a cover with exceptions using disjoint pairs, then extend."""
from collections import Counter
from itertools import combinations
from basics import independent, key, need, subsets, valid


def partition(rows, prices, budgets):
    incidence = {x: [] for row in rows for x in row}
    for row in rows:
        need(len(row) >= 2, "short row")
        for x in row:
            incidence[x].append(row)
    light = {}
    for x, incident in sorted(incidence.items(), key=lambda p: key(p[0])):
        if len(incident) > 2:
            continue
        if all(sum(prices[z] for z in e if z != x) <= budgets[e] for e in incident):
            light[x] = incident
    pairs, mark = {}, {}
    for x, group in light.items():
        if len(group) == 2 and not any(e in pairs for e in group):
            a, b = group
            pairs[a], pairs[b] = b, a
            mark[a] = mark[b] = x
    for x, group in light.items():
        for e in group:
            mark.setdefault(e, x)
    return pairs, mark


def plan(rows, prices=None, budgets=None, gap=0, stats=None):
    """For unit prices take b(e)=|e|-1. Use exact search only on the small core."""
    if prices is None:
        prices = {x: 1 for x in set().union(*rows)}
    if budgets is None:
        budgets = {e: len(e)-1 for e in rows}
    need(all(prices[x] >= 0 for e in rows for x in e), "negative price")
    need(all(budgets[e] >= 0 for e in rows), "negative budget")
    if stats is None:
        stats = Counter()
    pairs, mark = partition(rows, prices, budgets)
    b = frozenset(pairs)
    x = rows - b
    p = frozenset()
    finance = lambda s: sum(budgets[e] for e in s)
    last = (-1, 0)
    while True:
        p0 = p & b
        potential = (len(p0), finance(p))
        need(last < potential, "restart without gain")
        need(independent(p), "bad start")
        last = potential
        q = p0
        stats["phases"] += 1
        while True:
            payments = set().union(*(e - {mark[e]} for e in q))
            t = next((e for e in sorted(b-p0, key=key) if not e & payments), None)
            if t is None:
                break
            owners = [e for e in q if t & e]
            if not owners:
                p = q | {t}
                stats["first"] += 1
                break
            need(owners == [pairs[t]] and pairs[t] in p0, "illegal switch")
            q = q - {pairs[t]} | {t}
            stats["switches"] += 1
        if t is not None:
            continue
        rest = {e for e in x if not e & payments}
        need(all(not v & e for v in q for e in rest), "unpaid contact")
        r = set()
        for e in sorted(rest, key=key):
            if e not in mark or e & payments:
                continue
            need(all(mark[e] not in f for f in x if f != e), "nonprivate mark")
            r.add(e)
            payments.update(e - {mark[e]})
        core = frozenset(e for e in rest if not e & payments)
        if core:
            stats["core calls"] += 1
            r.update(max((s for s in subsets(core) if independent(s)), key=finance))
            points = set().union(*core)
            budget = finance(r & core) + gap
            choices = (set(c) for size in range(len(points)+1)
                       for c in combinations(sorted(points, key=key), size)
                       if sum(prices[a] for a in c) <= budget
                       and all(f.intersection(c) for f in core))
            extra = next(choices, None)
            need(extra is not None, "insufficient core allowance")
            payments.update(extra)
        need(independent(q | r), "overlap after extension")
        if finance(q | r) > finance(p):
            p = q | r
            stats["second"] += 1
            continue
        valid(rows, p, payments, prices, budgets, gap)
        return p, frozenset(payments)
