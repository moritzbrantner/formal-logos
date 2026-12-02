"""Finite structural checks for TruthCore/Causality/ConstitutiveSupply.lean, not Lean certification.

Existence tokens are 0..n-1, exercise tokens n..2*n-1. A recipe
(effect, contributors, enablers) is a positive rule. All native exercise
rules require their own bearer as enabler and no productive contributor.
"""
from itertools import product


def closure(rules, stops, full):
    seen = set(stops)
    while True:
        extra = {
            t for t, c, e in rules if (c | e if full else c) <= seen
        }
        nxt = seen | extra
        if nxt == seen:
            return seen
        seen = nxt


def native(n):
    return [(n + b, set(), {b}) for b in range(n)]


def check_whole():
    # 0,1 are constituents; 2 is the productive whole; 3 is an outside root.
    n = 4
    rules = native(n) + [
        (0, {n + 2}, set()),
        (1, {n + 2}, set()),
        (2, set(), {0, 1}),
    ]
    all_on = set(range(2 * n))
    assert closure(rules, {3}, False) == all_on
    assert closure(rules, {3}, True) == {3, n + 3}
    assert {3} | {t for t, c, e in rules if c | e <= all_on} == all_on
    # Retain the old constitution alternative and add genuinely sufficient
    # input from the independently supplied outside bearer.
    escaped = rules + [(2, {n + 3}, set())]
    assert closure(escaped, {3}, True) == all_on
    print("Matched whole controls passed")


def check_cut():
    n = 3
    d = {0, 1}
    cut = d | {n + b for b in d}
    opts = [
        rule
        for b in sorted(d)
        for a in sorted(cut)
        for rule in [(b, {a}, set()), (b, set(), {a})]
    ]
    count = 0
    for mask in range(1 << len(opts)):
        rules = native(n) + [
            g for i, g in enumerate(opts) if mask >> i & 1
        ]
        assert not closure(rules, {2}, True) & cut
        count += 1
    print(f"{count:,} trap-preserving configurations passed")


def check_path_audit():
    n = 3
    edges = [(a, b) for a in range(n) for b in range(n) if a != b]
    checks = positive = 0
    opts = [
        [None]
        + [(b, set(), {a}) for a in range(n) if a != b]
        + [(b, {n + a}, set()) for a in range(n) if a != b]
        for b in range(n)
    ]
    for mask in range(1 << len(edges)):
        graph = {edge for i, edge in enumerate(edges) if mask >> i & 1}
        roots = {b for b in range(n) if not any(y == b for _, y in graph)}
        for records in product(*opts):
            rules = native(n) + [r for r in records if r is not None]
            gaps = {
                b
                for b, c, _ in rules
                if b < n and not any((a - n, b) in graph for a in c if a >= n)
            }
            reachable = roots | gaps
            while True:
                nxt = reachable | {b for a, b in graph if a in reachable}
                if nxt == reachable:
                    break
                reachable = nxt
            supplied = closure(rules, roots, True)
            for b in range(n):
                checks += 1
                if b in supplied:
                    positive += 1
                    assert b in reachable
    print(f"{checks:,} path-audit cases passed ({positive:,} supplied)")


if __name__ == "__main__":
    check_whole()
    check_cut()
    check_path_audit()
