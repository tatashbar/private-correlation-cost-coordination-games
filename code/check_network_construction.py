#!/usr/bin/env python3
"""Exact finite-instance check of the tree-offset construction (pairwise networks).

Only Python's standard library is required. Counts and certificates use integers
or Fraction. The program verifies specific examples, not the asymptotic theorem,
optimality, or the lower-bound entropy argument. The tree and the jump lengths
are taken from the edge weights, not from the separating costs.
"""
from collections import defaultdict
from fractions import Fraction as F
from itertools import permutations, product
from math import gcd

HALF = F(1, 2)


def require(claim, label):
    if not claim:
        raise ValueError(label)


def ceil(r):
    return -(-r.numerator // r.denominator)


def maximum_tree(n, weights):
    roots = list(range(n))

    def find(i):
        while roots[i] != i:
            i = roots[i]
        return i

    tree = []
    for (i, j), w in sorted(weights.items(), key=lambda item: (-item[1], item[0])):
        if w <= 0 or find(i) == find(j):
            continue
        roots[find(j)] = find(i)
        tree.append((i, j))
    require(len(tree) == n - 1, "the finite fixtures must be connected")
    return tuple(tree)


def rooted_paths(n, tree):
    adjacent = [[] for _ in range(n)]
    for e, (i, j) in enumerate(tree):
        adjacent[i].append((j, e))
        adjacent[j].append((i, e))
    parents = [None] * len(tree)
    paths = [None] * n
    paths[0] = ()
    stack = [0]
    while stack:
        i = stack.pop()
        for j, e in adjacent[i]:
            if paths[j] is None:
                paths[j] = (*paths[i], e)
                parents[e] = i, j
                stack.append(j)
    return tuple(paths), tuple(parents)


def prefix_identity(n, weights):
    """Check every order and every prefix, or equivalently every vertex cut."""
    tests = 0
    for order in permutations(range(n)):
        hi = set()
        gains = []
        for i in order:
            gains.append(sum(w * (F((j if i == k else k) in hi) - HALF)
                             for (k, j), w in weights.items() if i in (k, j)))
            hi.add(i)
            crossing = sum(w for (i, j), w in weights.items() if (i in hi) != (j in hi))
            require(sum(gains) == -crossing / 2, "weighted prefix identity failed")
            tests += 1
    return tests


def add_range(d, lo, hi, val):
    d[lo] += val
    d[hi] -= val


def expand(d, lo, hi):
    value = 0
    out = {}
    for k in range(lo, hi):
        value += d.get(k, 0)
        if value:
            out[k] = value
    require(value + d.get(hi, 0) == 0, "range accumulator did not close")
    return out


def gain_at(i, t, b_gain, good_marginals, r, lower_gain):
    return b_gain[i].get(t, 0) + r * lower_gain[i] * good_marginals[i].get(t, 0)


def direct_bad_debits(n, weights, shift_table, H):
    """Independent small-chart check by enumerating the actual joint B atoms."""
    denominator = 2
    for w in weights.values():
        denominator = denominator * (2 * w.denominator) // gcd(denominator, 2 * w.denominator)
    weighted = {(i, j): int(w * denominator / 2) for (i, j), w in weights.items()}
    counts = [defaultdict(int) for _ in range(n)]
    for offset in shift_table.values():
        for base in range(1, H + 1):
            t = tuple(base + x for x in offset)
            for (i, j), loss in weighted.items():
                require(t[i] != t[j], "direct check found an edge tie")
                debit = loss if t[j] < t[i] else -loss
                counts[i][t[i]] += debit
                counts[j][t[j]] -= debit
    scale = denominator * len(shift_table) * H
    return [{t: F(x, scale) for t, x in row.items() if x} for row in counts]


def certify_order(all_labels, b_gain, good_marginals, r, lower_gain):
    # Bad labels are activated in increasing integer order. There are no ties
    # across the endpoints of any positively weighted bad-state edge.
    # Good-state gains are at least lower_gain by construction regardless of
    # which good-state types have already adopted.
    for i in range(len(all_labels)):
        require(sum(good_marginals[i].values()) == 1, "G marginal does not sum to one")
        require(min(good_marginals[i].values()) > 0, "G marginal has nonpositive mass")
        for actions in product((0, 1), repeat=len(all_labels) - 1):
            # This loop only confirms that the listed lower_gain is positive.
            # Activation below is tested at lower_gain, the worst case for any
            # good-state gain bounded below by it.
            actual_gain = lower_gain[i] + F(sum(actions), 10)
            require(actual_gain >= lower_gain[i] > 0, "invalid G gain bound")
    for t, i in sorted((t, i) for i, labels in enumerate(all_labels) for t in labels):
        require(gain_at(i, t, b_gain, good_marginals, r, lower_gain) > 0,
                "activation inequality is not strict")
    # Good-only labels (None) can be moved to the beginning of the order.
    # For bad-state incentives this changes nothing, since their B mass is 0.


def run_case(name, n, weights, p, base_factor, lower_gain, mutate=False):
    q = 1 - p
    r = p / q
    cut_tests = prefix_identity(n, weights)
    tree = maximum_tree(n, weights)
    paths, parents = rooted_paths(n, tree)
    w_max = max(weights.values())
    K = max(1, ceil(w_max / r))
    H = base_factor * K
    M = 1 << len(tree)
    lengths = tuple(min(K, max(1, w_max // weights[e])) for e in tree)
    jumps = tuple(tuple(sign * (M * k + (1 << e))
                        for k in range(1, L + 1) for sign in (-1, 1))
                  for e, L in enumerate(lengths))

    shift_table = {}
    recovered = set()
    for z in product(*jumps):
        a = tuple(sum(z[e] for e in chain) for chain in paths)
        # Decoding the vector of actual labels a+S yields S at the root
        # and z_e as child minus parent. Check at both ends of the base range.
        for s in (1, H):
            labels = tuple(s + shift for shift in a)
            got = (labels[0], tuple(labels[j] - labels[i] for i, j in parents))
            require(got == (s, z), "offset injection failed")
        require(a not in recovered, "two jump choices produced the same relative labels")
        recovered.add(a)
        shift_table[z] = a

    N = len(shift_table)
    lo = 1 + min(min(a) for a in shift_table.values())
    hi = H + 1 + max(max(a) for a in shift_table.values())
    b_counts = [defaultdict(int) for _ in range(n)]
    b_debits = [defaultdict(F) for _ in range(n)]
    for a in shift_table.values():
        for i in range(n):
            add_range(b_counts[i], 1 + a[i], H + 1 + a[i], 1)

    total_tv_tested = 0
    for (i, j), w in sorted(weights.items()):
        ep = set(paths[i]) ^ set(paths[j])
        require(ep and min(weights[tree[e]] for e in ep) >= w,
                "maximum spanning tree bottleneck inequality failed")
        signed = {i: defaultdict(int), j: defaultdict(int)}
        shifts = {i: 0, j: 0}
        for z, a in shift_table.items():
            diff = a[i] - a[j]
            require(diff % M != 0, "binary residue separator failed")
            sign = 1 if diff > 0 else -1
            flipped = tuple(-x if e in ep else x for e, x in enumerate(z))
            b = shift_table[flipped]
            require(b[i] - b[j] == -diff, "path sign flip did not reverse the order")
            for k, sig in ((i, sign), (j, -sign)):
                add_range(signed[k], 1 + a[k], H + 1 + a[k], sig)
                shifts[k] += min(H, abs(a[k] - b[k]))
        for k in (i, j):
            values = expand(signed[k], lo, hi)
            L1 = sum(abs(v) for v in values.values())
            require(sum(values.values()) == 0, "signed gain lost cancellation")
            # Pairing with the sign-flipped profile and dividing by two gives
            # L1 <= mean clipped translation distance / H after normalization.
            require(L1 <= shifts[k], "signed translation variation bound failed")
            # Coarser closed-form bound: the label changes only on this path.
            theoretical = sum(2 * (M * lengths[e] + (1 << e))
                              for e in ep if e in paths[k])
            require(shifts[k] <= N * min(H, theoretical), "pointwise shift envelope failed")
            for t, count in values.items():
                b_debits[k][t] += w * F(count, 2 * N * H)
            total_tv_tested += 1

    direct_enum = N * H <= 40000
    if direct_enum:
        observed = direct_bad_debits(n, weights, shift_table, H)
        optimized = [{t: x for t, x in row.items() if x} for row in b_debits]
        require(observed == optimized, "direct profile enumeration disagrees with offset method")

    b_marginals = [expand(counts, lo, hi) for counts in b_counts]
    for counts in b_marginals:
        require(sum(counts.values()) == N * H, "B marginal mass is not one")
        require(max(counts.values()) <= N, "marginal atom exceeds 1/H")
    # This is an exact entropy *support bound*, not a numeric entropy computation.
    # H(Sig_joint | B) = log(N*H) by injection; each marginal H_i is between
    # log(H) (max atom <= 1/H) and log(size of its support).
    lower_exp_tc = F(H ** (n - 1), N)
    upper_exp_tc = F(1, N * H)
    for counts in b_marginals:
        upper_exp_tc *= len(counts)
    require(lower_exp_tc <= upper_exp_tc, "entropy support bounds crossed")
    forest_exp = F(1)
    for edge in tree:
        forest_exp *= max(F(1), weights[edge] / r)

    g_marginals = []
    spends = []
    for i, counts in enumerate(b_marginals):
        fund = {t: max(F(0), -b_debits[i].get(t, 0)) / (r * lower_gain[i])
                for t in counts}
        spent = sum(fund.values())
        spends.append(spent)
        require(spent < 1, "G budget exhausted")
        crumb = (1 - spent) / (2 * len(fund))
        good = {t: val + crumb for t, val in fund.items()}
        good[None] = (1 - spent) / 2
        g_marginals.append(good)

    certify_order(b_marginals, b_debits, g_marginals, r, lower_gain)

    if mutate:
        (i, t) = next((i, t) for i, ds in enumerate(b_debits) for t, v in ds.items() if v < 0)
        altered = [g.copy() for g in g_marginals]
        altered[i][None] += altered[i].pop(t)
        try:
            certify_order(b_marginals, b_debits, altered, r, lower_gain)
        except ValueError as exc:
            require(str(exc) == "activation inequality is not strict", "wrong mutation failure")
        else:
            raise ValueError("missing G funding was not rejected")

    print(f"{name}: n={n}; p={p}; K={K}; H={H}; L={lengths}; B support={N*H}")
    print(f"  exact checks: {cut_tests} order prefixes, {total_tv_tested} signed-edge TV bounds")
    print(f"  spent G credit <= {max(spends)}; strict activation PASS")
    print(f"  exp(TC_B) / exp(forest expression) support bounds: "
          f"[{lower_exp_tc/forest_exp}, {upper_exp_tc/forest_exp}]")
    if direct_enum:
        print("  independent joint-profile enumeration reproduces every B debit")
    if mutate:
        print("  altered chart lacking G funding: correctly rejected")
    return tree, K, lengths, forest_exp


def main():
    run_case("heterogeneous graph", 4,
             {(0, 1): F(1), (1, 2): F(1, 2), (2, 3): F(1, 8),
              (0, 2): F(1, 3), (0, 3): F(1, 16)},
             F(1, 17), 64, (F(1), F(3, 4), F(1, 2), F(5, 4)), mutate=True)
    for m in (4, 8, 16):
        _, K, lengths, forest_exp = run_case(
            f"weak-edge scale {m}", 3,
            {(0, 1): F(1), (1, 2): F(1, m), (0, 2): F(1, m*m)},
            F(1, m + 1), 32, (F(1), F(1), F(1)))
        require(K == m and lengths == (1, m) and forest_exp == m,
                "weak edge was incorrectly charged a logarithmic factor")
    print("All exact finite-construction checks passed.")


if __name__ == "__main__":
    main()

