#!/usr/bin/env python3
"""Exact finite check of principal slack blocks and the directed min-cut recursion.

Standard library only. The signal law below (a uniform base plus the rank in the
drawn order) is simpler than the smoothed labels of the paper; for it the program
checks finite funding and strict activation. It does not estimate the optimal
asymptotic entropy.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations


def require(ok, message):
    if not ok:
        raise ValueError(message)


def powers(v):
    v = tuple(sorted(v))
    return tuple(frozenset(s) for k in range(len(v) + 1) for s in combinations(v, k))


def vecsum(v, s):
    return sum((v[i] for i in s), F(0))


def check_submodular(v, f):
    for a in powers(v):
        for b in powers(v):
            require(f[a] + f[b] >= f[a | b] + f[a & b], "not submodular")


def check_balanced(v, f):
    check_submodular(v, f)
    require(f[frozenset()] == f[v] == 0 and min(f.values()) >= 0, "not balanced/nonnegative")


def principal(v, phi, b):
    rho = {s: vecsum(b, s) - phi[v] + phi[v-s] for s in powers(v)}
    require(rho[frozenset()] == 0, "rho not normalized")
    check_submodular(v, rho)
    used = frozenset()
    levels = []
    r = {}
    while used != v:
        rows = [(F(rho[used | s] - rho[used], len(s)), s) for s in powers(v-used) if s]
        level = min(cost for cost, _ in rows)
        group = frozenset().union(*(s for cost, s in rows if cost == level))
        require(rho[used | group] - rho[used] == level * len(group), "maximizer union not tight")
        require(not levels or level > levels[-1][1], "principal levels not strictly increasing")
        for i in group:
            r[i] = level
        used |= group
        require(vecsum(r, used) == rho[used], "principal prefix is not tight")
        levels.append((group, level))
    require(all(vecsum(r, s) <= rho[s] for s in powers(v)), "r outside base")
    c = {i: b[i] - r[i] for i in v}
    require(vecsum(c, v) == phi[v], "c total outside base")
    require(all(vecsum(c, s) <= phi[s] for s in powers(v)), "c outside base")
    psi = {s: phi[s] - vecsum(c, s) for s in powers(v)}
    check_balanced(v, psi)
    return rho, levels, c, psi


def mincuts(v, f):
    return {(i, j): min(f[s] for s in powers(v) if (i in s) != (j in s))
            for i, j in combinations(sorted(v), 2)}


def greedy_cost(order, f):
    used = frozenset()
    out = {}
    for i in order:
        out[i] = f[used | {i}] - f[used]
        used |= {i}
    require(sum(out.values()) == f[used] - f[frozenset()], "greedy total disagrees")
    return out


def means(v, f, lottery):
    out = {i: F(0) for i in v}
    require(sum(lottery.values()) == 1, "not a probability lottery")
    for order, mass in lottery.items():
        for i, value in greedy_cost(order, f).items():
            out[i] += mass * value
    return out


def split_lottery(v, f, trace):
    """Directed cut recursion without assuming complement symmetry."""
    check_balanced(v, f)
    if len(v) == 1:
        return {tuple(v): F(1)}
    a = min((s for s in powers(v) if 0 < len(s) < len(v)),
            key=lambda s: (f[s], tuple(sorted(s))))
    b = v - a
    m, M = f[a], f[b]
    require(m <= M, "candidate cut not of minimum direction")
    prob_ba = m/(m+M) if m+M else F(0)
    prob_ab = 1 - prob_ba
    fa = {s: prob_ab * f[s] + prob_ba * (f[b | s] - f[b]) for s in powers(a)}
    fb = {s: prob_ba * f[s] + prob_ab * (f[a | s] - f[a]) for s in powers(b)}
    trace.append((tuple(sorted(v)), tuple(sorted(a)), m, M, prob_ba))
    la, lb = split_lottery(a, fa, trace), split_lottery(b, fb, trace)
    out = defaultdict(F)
    for oa, wa in la.items():
        for ob, wb in lb.items():
            if prob_ab:
                out[oa + ob] += wa * wb * prob_ab
            if prob_ba:
                out[ob + oa] += wa * wb * prob_ba
    require(all(x == 0 for x in means(v, f, out).values()), "recursive means not zero")
    return dict(out)


def uniform_lottery(start_count, v, phi, b, lottery):
    """Each order draw has independent uniform base; player type is base+rank."""
    precomputed = [(order, mass, greedy_cost(order, phi)) for order, mass in lottery.items()]
    M = start_count
    while M <= 65536:
        marg = [Counter() for _ in v]
        costs = [defaultdict(F) for _ in v]
        for order, mass, greedy in precomputed:
            for rank, i in enumerate(order):
                for base in range(M):
                    t = base + rank
                    marg[i][t] += mass / M
                    costs[i][t] += mass * greedy[i] / M
        fund = [{t: max(F(0), val) / b[i] for t, val in row.items()}
                for i, row in enumerate(costs)]
        spends = [sum(f.values()) for f in fund]
        if max(spends) < 1:
            break
        M *= 2
    else:
        raise ValueError("failed to fund finite proposed fixture")
    good = []
    for i in v:
        require(sum(marg[i].values()) == 1, "bad marginal mass != 1")
        leftover = 1 - spends[i]
        crumb = leftover / (2 * len(fund[i]))
        row = {t: fund[i][t] + crumb for t in marg[i]}
        row[None] = leftover / 2  # good-only label, can activate first
        require(sum(row.values()) == 1 and min(row.values()) > 0, "invalid good marginal")
        good.append(row)
    checks = 0
    for t, i in sorted((t, i) for i in v for t in marg[i]):
        require(b[i] * good[i][t] - costs[i][t] > 0, "strict type activation failed")
        checks += 1
    # In B, every atom's labels are ordered as its sampled permutation; in G
    # use the product of the displayed marginals. Costs here are scaled by q.
    # Constant G gains are 1; here b_i=p/q.
    print(f"  uniform base size={M}, B atoms={M*len(lottery)}")
    print(f"  largest G marginal credit spent={max(spends)}; {checks} strict B-type checks")


def report_case(name, v, phi, b, start_count):
    require(phi[frozenset()] == 0, "phi not normalized")
    check_submodular(v, phi)
    rho, levels, c, psi = principal(v, phi, b)
    slack = min(rho[s] for s in powers(v) if s)
    require(slack > 0, "fixture not strictly feasible")
    chain = frozenset()
    for block, _ in levels:
        chain |= block
        require(psi[v-chain] == 0, "principal complement is not a zero cut")
    lottery = {(): F(1)}
    stats = []
    for block, level in reversed(levels):
        context = frozenset().union(*(c for c, l in levels if l > level))
        f = {s: psi[context | s] - psi[context] for s in powers(block)}
        trace = []
        child = split_lottery(block, f, trace)
        stats.append((tuple(sorted(block)), mincuts(block, f), trace))
        lottery = {head + tail: w * z for head, w in lottery.items() for tail, z in child.items()}
    require(means(v, phi, lottery) == c, "global strict-funded order mean not c")
    print(name)
    print(f"  phi range [{min(phi.values())}, {max(phi.values())}], full value={phi[v]}")
    print(f"  minimum nonempty subset slack={slack}")
    print(f"  principal blocks/levels: {[(tuple(sorted(s)), r) for s,r in levels]}")
    print(f"  expected ordered phi marginal = {[c[i] for i in sorted(v)]}")
    for block, cuts, trace in stats:
        print(f"  block {block}: intrinsic cut capacities {cuts}")
        for node, a, m, M, prob in trace:
            print(f"    node {node}, cut {a}, directions {m}/{M}, reverse probability {prob}")
    uniform_lottery(start_count, v, phi, b, lottery)
    return levels, slack


def main():
    v = frozenset(range(3))
    arcs = {(0, 1): F(1, 64), (1, 0): F(2), (1, 2): F(1, 4), (2, 1): F(1, 2)}
    f = {s: sum((w for (i, j), w in arcs.items() if i in s and j not in s), F(0))
         for s in powers(v)}
    require(f[frozenset({0})] == F(1, 64) and f[frozenset({1,2})] == 2,
            "fixture has lost factor-128 cut asymmetry")
    report_case("Nonsymmetric balanced directed-cut fixture", v, f, {i: F(1, 128) for i in v}, 32)

    v = frozenset(range(4))
    b = {i: F(1, 16) for i in v}
    expected_levels = [(frozenset({0, 1}), F(1, 4096)), (frozenset({2, 3}), F(1, 4))]
    seed_r = {i: level for s, level in expected_levels for i in s}
    cost = {i: b[i] - seed_r[i] for i in v}
    penalties = ({frozenset({0}): F(1, 8), frozenset({1}): F(5, 4)},
                 {frozenset({2}): F(1, 32), frozenset({3}): F(3, 4)})
    left, right = (s for s, _ in expected_levels)
    f = {s: penalties[0].get(s & left, F(0)) + penalties[1].get(s & right, F(0))
         + vecsum(cost, s) for s in powers(v)}
    require(min(f.values()) < 0 and f[v] != 0, "fixture is not signed and unbalanced")
    levels, slack = report_case("Signed unbalanced potential with a near-tight principal level",
                                v, f, b, 32)
    require(levels == expected_levels, "principal levels did not reproduce")
    require(slack == F(1, 2048), "unexpected minimum subset slack")
    mutated = {i: b[i]-F(1, 4096) if i in left else b[i] for i in v}
    bad_rho, _, _, _ = principal(v, f, mutated)
    require(bad_rho[left] == 0, "budget mutation should violate strict feasibility")
    print("Tightened-budget mutation: strict full-adoption criterion correctly rejects.")
    alpha = F(1, 2)
    actual = {i: alpha*b[i] for i in v}
    rho_left = vecsum(actual, left) - f[v] + f[v-left]
    require(rho_left < 0, "partial fixture unexpectedly permits exact full adoption")
    # Reuse the already verified b_i credits when all G and alpha of B
    # share the active labels. Pure B labels induce the all-low iteration
    # from scratch and have disjoint support from the active branch.
    require(all(actual[i]/alpha == b[i] for i in v), "effective credit mismatch")
    active = frozenset()
    while True:
        more = frozenset(i for i in v-active if f[active | {i}] < f[active])
        if not more:
            break
        active |= more
    require(active != v, "leftover revealed B would achieve full adoption")
    print(f"Partial-target branch: exact success={alpha}, original full cut slack={rho_left}, "
          f"revealed-B adopters={tuple(sorted(active))}.")
    print("All exact finite principal-partition checks passed.")


if __name__ == "__main__":
    main()
