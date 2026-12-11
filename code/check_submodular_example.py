#!/usr/bin/env python3
"""Standalone exact check of a nonpairwise submodular-potential example."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, permutations, product


N = 4
V = frozenset(range(N))
BASE_DATES = 256
P = F(1, 9)
Q = 1 - P


def require(ok, message):
    if not ok:
        raise ValueError(message)


def phi(s):
    return min(len(s), N - len(s))


def bad_gain(i, s):
    return phi(s) - phi(s | {i})


def all_sets(v):
    return [frozenset(s) for k in range(len(v) + 1) for s in combinations(sorted(v), k)]


def main():
    subsets = all_sets(V)
    require(phi(frozenset()) == phi(V) == 0, "not normalized")
    for a in subsets:
        require(phi(a) == phi(V-a), "not symmetric")
        for b in subsets:
            require(phi(a) + phi(b) >= phi(a | b) + phi(a & b), "not submodular")
    cuts = {(i, j): min(phi(s) for s in subsets if (i in s) != (j in s))
            for i, j in combinations(sorted(V), 2)}
    require(all(w == 1 for w in cuts.values()), "unexpected intrinsic cut capacities")

    # A pairwise graph has a constant marginal change for adding j to i's
    # payoff context. Here the same edge's increment is 0, 2, or 0.
    contexts = (frozenset(), frozenset({2}), frozenset({2, 3}))
    diffs = tuple(bad_gain(0, s | {1}) - bad_gain(0, s) for s in contexts)
    require(diffs == (0, 2, 0), "expected genuinely nonpairwise gains")
    for order in permutations(V):
        before = frozenset()
        prefix_value = 0
        for i in order:
            prefix_value += bad_gain(i, before)
            before |= {i}
            require(prefix_value == -phi(before), "prefix identity failed")
        for i in V:
            before = frozenset(order[:order.index(i)])
            after = V - (before | {i})
            require(bad_gain(i, before) == -bad_gain(i, after), "reverse order is not antithetic")

    # The min-cut graph is complete at weight one, so any spanning tree is
    # maximum. Choose the star at 0 and L_f=1 on each tree edge.
    tree = tuple((0, i) for i in range(1, N))
    modulus = 1 << len(tree)
    magnitudes = tuple(modulus + (1 << e) for e in range(len(tree)))
    shifts = [(0, *[sign * z for sign, z in zip(signs, magnitudes)])
              for signs in product((-1, 1), repeat=len(tree))]
    B = []
    for shift in shifts:
        for s in range(1, BASE_DATES + 1):
            labels = tuple(s + t for t in shift)
            require(len({x % modulus for x in labels}) == N, "tree offset residues tied")
            require(tuple(labels[i] - labels[0] for i in range(1, N)) == shift[1:],
                    "tree-offset inverse failed")
            B.append(labels)
    atom_count = len(B)
    require(len(set(B)) == atom_count, "independent offset chart is not injective")

    b_counts = [Counter() for _ in V]
    b_gains = [Counter() for _ in V]
    for labels in B:
        before = frozenset()
        for i in sorted(V, key=labels.__getitem__):
            t = labels[i]
            b_counts[i][t] += 1
            b_gains[i][t] += bad_gain(i, before)
            before |= {i}

    max_funding = F(0)
    g_marginals = []
    for i in V:
        require(sum(b_counts[i].values()) == atom_count, "bad probabilities do not sum to one")
        require(sum(b_gains[i].values()) == 0, "signed gain failed cancellation")
        l1 = sum(abs(x) for x in b_gains[i].values())
        # Flip all offsets to reverse the ranks and their signed increments.
        # For fixed shift the two translated uniform base intervals differ
        # at their boundaries; dividing the pairing identity by two gives:
        tv_count_bound = sum(min(BASE_DATES, 2 * abs(shift[i])) for shift in shifts)
        require(l1 <= tv_count_bound, "antithetic translation bound failed")
        debt = {t: F(max(0, -b_gains[i][t]), atom_count) for t in b_counts[i]}
        # G gains equal 1 + number of adopting opponents/10, so fund at 1.
        good = {t: Q * amount / P for t, amount in debt.items()}
        spent = sum(good.values())
        max_funding = max(max_funding, spent)
        require(spent < 1, "insufficient good-state credit")
        crumb = (1 - spent) / (2 * len(good))
        good = {t: amount + crumb for t, amount in good.items()}
        good[None] = (1 - spent) / 2
        require(sum(good.values()) == 1 and min(good.values()) > 0, "invalid G marginal")
        g_marginals.append(good)
    for t, i in sorted((t, i) for i in V for t in b_counts[i]):
        activation_lower_bound = Q * F(b_gains[i][t], atom_count) + P * g_marginals[i][t]
        require(activation_lower_bound > 0, "strict least-equilibrium activation failed")

    exp_lower = F(BASE_DATES ** (N-1), len(shifts))
    exp_upper = F(1, atom_count)
    for counts in b_counts:
        require(max(counts.values()) <= len(shifts), "bad marginal max atom is too high")
        exp_upper *= len(counts)
    require(exp_lower <= exp_upper, "entropy support bounds inconsistent")
    print(f"n={N}; potential by coalition size: {[phi(frozenset(range(k))) for k in range(N+1)]}")
    print(f"all {len(cuts)} minimum separating cuts have weight 1; spanning tree: {tree}")
    print(f"submodularity, symmetry, prefix telescoping and antithetic ranks: PASS")
    print(f"nonpairwise context increments: {diffs}")
    print(f"B support={atom_count}; distinct rank residues and exact decoding: PASS")
    print(f"maximum G marginal credit spent: {max_funding}; strict activation: PASS")
    print(f"support bounds on exp(TC_B): [{exp_lower}, {exp_upper}]")
    print("All exact finite submodular-construction checks passed.")


if __name__ == "__main__":
    main()
