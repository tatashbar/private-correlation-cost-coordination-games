#!/usr/bin/env python3
"""Independent exact check of "The Cost of Private Correlation in Coordination Games".

Written from the paper's statements only (it shares no code with the other programs).
Standard library only; reads and writes no files; no network.
Usage:  python3 -I -B check_independent.py struct|sim|tree
  struct : structural claims (principal partition, base vector, similarities,
           Lemma 3, cluster localization, recursion claims, pair-scale
           comparison), plus an exact LP over order lotteries that tests the
           full and partial feasibility criteria (rho > 0 at effective odds).
  sim    : explicit finite experiments built from the paper's order lottery
           (uniform base), least equilibrium computed by direct monotone
           activation (not a witness order); full and partial targets.
  tree   : the Section 4 tree-offset experiment exactly as written, least
           equilibrium by direct activation, exact entropies, TC - forest sum.
"""
import sys, math, random, time
from fractions import Fraction as F
from itertools import permutations, combinations

FAIL = []


def check(ok, msg):
    if not ok:
        FAIL.append(msg)
        if len(FAIL) <= 30:
            print("  FAIL:", msg)


def pc(x):
    return bin(x).count("1")


def subs(U):
    """all submasks of U"""
    s = U
    out = []
    while True:
        out.append(s)
        if s == 0:
            break
        s = (s - 1) & U
    return out


def is_submod(f, U):
    S = subs(U)
    return all(f[a] + f[b] >= f[a | b] + f[a & b] for a in S for b in S)


# ---------------------------------------------------------------- generators
WTS = [F(0), F(1, 64), F(1, 16), F(1, 8), F(1, 3), F(1, 2), F(1), F(2), F(5)]


def gen_sym(rng, n):
    N = 1 << n
    V = N - 1
    f = [F(0)] * N
    kind = rng.choice(["graph", "hyper", "card", "mix"])
    if kind in ("graph", "mix"):
        for i, j in combinations(range(n), 2):
            w = rng.choice(WTS)
            for A in range(N):
                if (A >> i & 1) != (A >> j & 1):
                    f[A] += w / 2
    if kind in ("hyper", "mix"):
        for _ in range(rng.randint(1, 3)):
            e = rng.randint(1, V)
            if pc(e) < 2:
                continue
            w = rng.choice(WTS[1:])
            for A in range(N):
                if (A & e) and (e & ~A):
                    f[A] += w
    if kind in ("card", "mix"):
        w = rng.choice(WTS[1:])
        for A in range(N):
            f[A] += w * min(pc(A), n - pc(A))
    return f, kind


def gen_gen(rng, n):
    """general submodular, phi(empty)=0, possibly signed, unbalanced, asymmetric"""
    N = 1 << n
    f = [F(0)] * N
    for i in range(n):
        for j in range(n):
            if i != j and rng.random() < 0.6:
                w = rng.choice(WTS)
                for A in range(N):
                    if (A >> i & 1) and not (A >> j & 1):
                        f[A] += w
    m = [rng.choice([F(-1), F(-1, 2), F(-1, 8), F(0), F(1, 4), F(1)]) for _ in range(n)]
    incs = sorted([rng.choice([F(-1), F(-1, 4), F(0), F(1, 4), F(1)]) for _ in range(n)], reverse=True)
    conc = [F(0)]
    for d in incs:
        conc.append(conc[-1] + d)
    for A in range(N):
        f[A] += sum(m[i] for i in range(n) if A >> i & 1) + conc[pc(A)]
    if rng.random() < 0.3:  # hypergraph coverage-type term (submodular)
        e = rng.randint(1, N - 1)
        w = rng.choice(WTS[1:])
        for A in range(N):
            if A & e:
                f[A] += w
    return f


# ---------------------------------------------------------------- paper objects
def rho_of(f, n, b):
    V = (1 << n) - 1
    return [sum((b[i] for i in range(n) if A >> i & 1), F(0)) - f[V] + f[V & ~A] for A in range(1 << n)]


def principal(f, n, b):
    """Paper Section 5 definition; returns blocks [(Cmask, level)], s, c."""
    V = (1 << n) - 1
    rho = rho_of(f, n, b)
    check(is_submod(rho, V), "rho not submodular")
    S = 0
    blocks = []
    s = [None] * n
    while S != V:
        R = V & ~S
        cand = [(F(rho[S | C] - rho[S], pc(C)), C) for C in subs(R) if C]
        lev = min(x for x, _ in cand)
        mins = [C for x, C in cand if x == lev]
        U = 0
        for C in mins:
            U |= C
        check(U in mins, "minimizers not closed under union")
        if blocks:
            check(lev > blocks[-1][1], "levels not strictly increasing")
        blocks.append((U, lev))
        for i in range(n):
            if U >> i & 1:
                s[i] = lev
        S |= U
    sv = lambda A: sum((s[i] for i in range(n) if A >> i & 1), F(0))
    S = 0
    for C, _ in blocks:
        S |= C
        check(sv(S) == rho[S], "s(S_j) != rho(S_j)")
    check(all(sv(A) <= rho[A] for A in range(1 << n)), "s(A) > rho(A)")
    c = [b[i] - s[i] for i in range(n)]
    cv = lambda A: sum((c[i] for i in range(n) if A >> i & 1), F(0))
    check(all(cv(A) <= f[A] for A in range(1 << n)), "c(A) > phi(A)")
    check(cv(V) == f[V], "c(V) != phi(V)")
    for i in range(n):
        check(f[V] - f[V & ~(1 << i)] <= c[i] <= f[1 << i], "c_i outside [phi(V)-phi(V-i), phi(i)]")
    psi = [f[A] - cv(A) for A in range(1 << n)]
    S = 0
    out = []
    for C, lev in blocks:
        S |= C
        H = V & ~S
        check(psi[H] == 0, "c(H_j) != phi(H_j)")
        chi = {A: psi[H | A] for A in subs(C)}
        check(is_submod(chi, C), "psi_j not submodular")
        check(min(chi.values()) >= 0 and chi[0] == 0 and chi[C] == 0, "psi_j not nonneg/zero at ends")
        out.append((C, lev, H, chi))
    return rho, out, s, c


def sep_costs(chi, U, n):
    lam = {}
    mem = [i for i in range(n) if U >> i & 1]
    for i, k in combinations(mem, 2):
        lam[(i, k)] = min(v for A, v in chi.items() if (A >> i & 1) != (A >> k & 1))
    return lam


def lp2(x):
    return max(0.0, math.log2(x)) if x > 0 else 0.0


def forest_sum(lam, r, n):
    par = list(range(n))

    def fd(x):
        while par[x] != x:
            x = par[x]
        return x
    tot = 0.0
    for (i, k), w in sorted(lam.items(), key=lambda t: -t[1]):
        if w <= 0:
            continue
        a, b2 = fd(i), fd(k)
        if a != b2:
            par[a] = b2
            tot += lp2(w / r)
    return tot


def forest_brute(lam, r, n):
    E = [e for e, w in lam.items() if w > 0]
    best = 0.0
    for mask in range(1 << len(E)):
        par = list(range(n))

        def fd(x):
            while par[x] != x:
                x = par[x]
            return x
        ok = True
        tot = 0.0
        for t, e in enumerate(E):
            if mask >> t & 1:
                a, b2 = fd(e[0]), fd(e[1])
                if a == b2:
                    ok = False
                    break
                par[a] = b2
                tot += lp2(lam[e] / r)
        if ok:
            best = max(best, tot)
    return best


# ---------------------------------------------------------------- exact simplex
def simplex_max(c, A, b):
    m, n = len(A), len(c)
    A = [row[:] for row in A]
    b = b[:]
    for i in range(m):
        if b[i] < 0:
            A[i] = [-x for x in A[i]]
            b[i] = -b[i]
    N = n + m
    T = [A[i] + [F(int(j == i)) for j in range(m)] + [b[i]] for i in range(m)]
    basis = [n + i for i in range(m)]

    def pivot(r, col):
        pv = T[r][col]
        T[r] = [x / pv for x in T[r]]
        for i in range(m):
            if i != r and T[i][col] != 0:
                fct = T[i][col]
                T[i] = [a - fct * bb for a, bb in zip(T[i], T[r])]
        basis[r] = col

    def run(obj, allowed):
        while True:
            enter = None
            for j in range(N):
                if not allowed[j] or j in basis:
                    continue
                rc = obj[j] - sum(obj[basis[i]] * T[i][j] for i in range(m))
                if rc > 0:
                    enter = j
                    break
            if enter is None:
                return "opt"
            best = None
            for i in range(m):
                if T[i][enter] > 0:
                    ratio = T[i][-1] / T[i][enter]
                    if best is None or ratio < best[0] or (ratio == best[0] and basis[i] < basis[best[1]]):
                        best = (ratio, i)
            if best is None:
                return "unb"
            pivot(best[1], enter)
    run([F(0)] * n + [F(-1)] * m, [True] * N)
    if sum(T[i][-1] for i in range(m) if basis[i] >= n) > 0:
        return None
    for i in range(m):
        if basis[i] >= n:
            for j in range(n):
                if T[i][j] != 0:
                    pivot(i, j)
                    break
    st = run(list(c) + [F(0)] * m, [True] * n + [False] * m)
    if st == "unb":
        return "unb"
    x = [F(0)] * n
    for i in range(m):
        if basis[i] < n:
            x[basis[i]] = T[i][-1]
    return sum(ci * xi for ci, xi in zip(c, x))


def lp_margin(f, n, b, alpha):
    """max t s.t. some lottery over (active set, activation order) has
    E[cost_i 1{i active}] + t <= b_i for all i and P(all active) >= alpha.
    These are exactly the necessary conditions used by the paper's proofs
    (strict activation summed over a player's types, constant G gains)."""
    V = (1 << n) - 1
    outs = []
    sets = [V] if alpha == 1 else range(1 << n)
    for S in sets:
        mem = [i for i in range(n) if S >> i & 1]
        for o in permutations(mem):
            cost = [F(0)] * n
            pre = 0
            for i in o:
                cost[i] = f[pre | 1 << i] - f[pre]
                pre |= 1 << i
            outs.append((S, cost))
    K = len(outs)
    nv = K + 2 + n + (1 if alpha != 1 else 0)
    rows, rhs = [], []
    rows.append([F(1)] * K + [F(0)] * (nv - K)); rhs.append(F(1))
    for i in range(n):
        row = [o[1][i] for o in outs] + [F(1), F(-1)] + [F(int(j == i)) for j in range(n)]
        if alpha != 1:
            row.append(F(0))
        rows.append(row); rhs.append(b[i])
    if alpha != 1:
        rows.append([F(int(o[0] == V)) for o in outs] + [F(0)] * (2 + n) + [F(-1)]); rhs.append(alpha)
    c = [F(0)] * K + [F(1), F(-1)] + [F(0)] * (nv - K - 2)
    return simplex_max(c, rows, rhs)


# ---------------------------------------------------------------- recursion
def recursion(U, chi, n, hanc, lam0, stats):
    """Paper Section 5.2 directed min-cut recursion; checks its claims; returns lottery."""
    check(is_submod(chi, U), "recursion node not submodular")
    check(chi[0] == 0 and chi[U] == 0 and min(chi.values()) >= 0, "node potential not normalized/nonneg")
    if pc(U) == 1:
        return {(U.bit_length() - 1,): F(1)}
    prop = [A for A in subs(U) if A and A != U]
    A = min(prop, key=lambda S: (chi[S], S))
    D = U & ~A
    m, M0 = chi[A], chi[D]
    t = m / (m + M0) if m + M0 else F(0)
    h = max([m] + hanc)
    loc = sep_costs(chi, U, n)
    memA = [i for i in range(n) if A >> i & 1]
    memD = [i for i in range(n) if D >> i & 1]
    for i in memA:
        for k in memD:
            e = (min(i, k), max(i, k))
            check(loc[e] == m, "split pair local cost != m")
            lam = lam0[e]
            stats["pairs"] += 1
            check(lam <= n * h, "pair-scale: lambda > n h")
            check(h <= 2 ** n * lam, "pair-scale: h > 2^n lambda  (lam=%s h=%s)" % (lam, h))
    cA = {S: (1 - t) * chi[S] + t * (chi[D | S] - M0) for S in subs(A)}
    cD = {T: (1 - t) * (chi[A | T] - m) + t * chi[T] for T in subs(D)}
    for S in subs(A):
        check(chi[S] - m <= cA[S] <= chi[S], "chi_A bounds")
    for T in subs(D):
        check(chi[A | T] - m <= cD[T] <= chi[A | T], "chi_D bounds")
    # marginal-cost difference and deviation
    for k in memA:
        for S in subs(A & ~(1 << k)):
            x1 = chi[S | 1 << k] - chi[S]                      # A first (prob 1-t)
            x2 = chi[D | S | 1 << k] - chi[D | S]              # D first (prob t)
            check(0 <= x1 - x2 <= m + M0, "cost difference outside [0,m+M0]")
            av = (1 - t) * x1 + t * x2
            check((1 - t) * abs(x1 - av) + t * abs(x2 - av) <= 2 * m, "E|dev| > 2m")
            stats["dev"] += 1
    for k in memD:
        for T in subs(D & ~(1 << k)):
            y1 = chi[A | T | 1 << k] - chi[A | T]              # A first
            y2 = chi[T | 1 << k] - chi[T]                      # D first
            check(0 <= y2 - y1 <= m + M0, "cost difference outside [0,m+M0] (D)")
            av = (1 - t) * y1 + t * y2
            check((1 - t) * abs(y1 - av) + t * abs(y2 - av) <= 2 * m, "E|dev| > 2m (D)")
            stats["dev"] += 1
    for X, cX in ((A, cA), (D, cD)):
        lc = sep_costs(cX, X, n)
        for e, v in lc.items():
            check(abs(v - loc[e]) <= m, "pair cost changed by more than m in child")
    la = recursion(A, cA, n, hanc + [m], lam0, stats)
    ld = recursion(D, cD, n, hanc + [m], lam0, stats)
    out = {}
    for oa, wa in la.items():
        for od, wd in ld.items():
            if 1 - t:
                out[oa + od] = out.get(oa + od, F(0)) + wa * wd * (1 - t)
            if t:
                out[od + oa] = out.get(od + oa, F(0)) + wa * wd * t
    # zero mean of chi-marginals
    for k in [i for i in range(n) if U >> i & 1]:
        mean = F(0)
        for o, w in out.items():
            pre = 0
            for i in o:
                if i == k:
                    mean += w * (chi[pre | 1 << i] - chi[pre])
                    break
                pre |= 1 << i
        check(mean == 0, "recursive mean not zero")
    return out


def global_lottery(f, n, b):
    rho, blocks, s, c = principal(f, n, b)
    stats = {"pairs": 0, "dev": 0}
    lot = {(): F(1)}
    for C, lev, H, chi in reversed(blocks):   # highest slack first
        lam0 = sep_costs(chi, C, n)
        child = recursion(C, chi, n, [], lam0, stats)
        lot = {a + o: w * z for a, w in lot.items() for o, z in child.items()}
    # mean phi-cost equals c
    for k in range(n):
        mean = F(0)
        for o, w in lot.items():
            pre = 0
            for i in o:
                if i == k:
                    mean += w * (f[pre | 1 << i] - f[pre])
                    break
                pre |= 1 << i
        check(mean == c[k], "global order mean != c")
    return rho, blocks, s, c, lot, stats


# ---------------------------------------------------------------- symmetric claims
def sym_checks(f, n):
    N = 1 << n
    V = N - 1
    lam = {(i, j): min(f[A] for A in range(N) if (A >> i & 1) and not (A >> j & 1))
           for i, j in combinations(range(n), 2)}
    L = lambda i, j: lam[(min(i, j), max(i, j))] if i != j else None
    for i, j, k in permutations(range(n), 3):
        check(L(i, k) >= min(L(i, j), L(j, k)), "similarity ultrametric fails")
    b = lambda i, A: f[A] - f[A | 1 << i]
    for i in range(n):
        for j in range(n):
            if i == j:
                continue
            for R in subs(V & ~(1 << i) & ~(1 << j)):
                d = b(i, R | 1 << j) - b(i, R)
                check(0 <= d <= 2 * L(i, j), "Lemma 3 (interaction bound) fails")
        for A in subs(V & ~(1 << i)):
            check(b(i, V & ~(1 << i) & ~A) == -b(i, A), "b_i not odd")
    # Kruskal clusters
    clus = {i: 1 << i for i in range(n)}
    chains = {i: [] for i in range(n)}
    for (i, j), w in sorted(lam.items(), key=lambda t: -t[1]):
        if w <= 0:
            continue
        X, Y = clus[i], clus[j]
        if X == Y:
            continue
        for x in range(n):
            for y in range(n):
                if X >> x & 1 and Y >> y & 1:
                    check(L(x, y) == w, "Kruskal merge cross similarity != m")
        C = X | Y
        for k in range(n):
            if C >> k & 1:
                chains[k].append((C, X if X >> k & 1 else Y, w))
                clus[k] = C

    def hC(i, C, S):
        Ci = C & ~(1 << i)
        return (b(i, S & C) - b(i, Ci & ~S)) / 2
    for i in range(n):
        for S in subs(V & ~(1 << i)):
            check(hC(i, 1 << i, S) == 0, "singleton h not zero")
            for C, D, m in chains[i]:
                d = hC(i, C, S) - hC(i, D, S)
                bound = 2 * sum(L(i, j) for j in range(n) if C >> j & 1 and not D >> j & 1)
                check(abs(d) <= bound, "|h^C-h^D| > 2 sum lambda")
                check(abs(d) <= 2 * n * m, "|h^C-h^D| > 2nm")
                Sr = (C & ~(1 << i)) & ~S
                d2 = hC(i, C, Sr) - hC(i, D, Sr)
                check(d2 == -d, "increment not odd under reversal in C")
            top = chains[i][-1][0] if chains[i] else 1 << i
            check(hC(i, top, S) == b(i, S), "component h != b_i")
    return lam


def network_checks(rng, n):
    N = 1 << n
    w = {e: rng.choice(WTS) for e in combinations(range(n), 2)}
    f = [sum((x for (i, j), x in w.items() if (A >> i & 1) != (A >> j & 1)), F(0)) / 2 for A in range(N)]
    lam = {(i, j): min(f[A] for A in range(N) if (A >> i & 1) and not (A >> j & 1)) for i, j in combinations(range(n), 2)}
    # bottleneck beta by Floyd-Warshall max-min
    beta = {}
    W = [[F(0)] * n for _ in range(n)]
    for (i, j), x in w.items():
        W[i][j] = W[j][i] = x
    for k in range(n):
        for i in range(n):
            for j in range(n):
                W[i][j] = max(W[i][j], min(W[i][k], W[k][j]))
    for i, j in lam:
        bt = W[i][j]
        check(bt / 2 <= lam[(i, j)] <= n * n * bt / 2, "beta/2 <= lambda <= n^2 beta/2 fails")

    def levels(sim):
        par = list(range(n))

        def fd(x):
            while par[x] != x:
                x = par[x]
            return x
        out = []
        for e, x in sorted(sim.items(), key=lambda t: -t[1]):
            if x > 0 and fd(e[0]) != fd(e[1]):
                par[fd(e[0])] = fd(e[1])
                out.append(x)
        return sorted(out)
    check(levels(w) == levels({e: W[e[0]][e[1]] for e in w}), "merge levels of w and beta differ")


# ---------------------------------------------------------------- least equilibrium
def least_eq(n, f, atoms, gm, p, q, g):
    """atoms: list of (prob, labels); gm[i]: dict label->G prob.  Constant G gain g[i].
    Monotone activation from all-low; a type activates when its conditional
    gain against currently active types is strictly positive."""
    idx = {}
    for a, (pr, lab) in enumerate(atoms):
        for i in range(n):
            idx.setdefault((i, lab[i]), []).append(a)
    types = set(idx) | {(i, t) for i in range(n) for t in gm[i]}
    gain = {}
    for ty in types:
        i, t = ty
        bm = sum((atoms[a][0] for a in idx.get(ty, [])), F(0))
        gain[ty] = q * bm * (f[0] - f[1 << i]) + p * g[i] * gm[i].get(t, F(0))
    active = set()
    am = [0] * len(atoms)
    st = [ty for ty in types if gain[ty] > 0]
    while st:
        ty = st.pop()
        if ty in active:
            continue
        active.add(ty)
        j, _ = ty
        for a in idx.get(ty, []):
            pr, lab = atoms[a]
            A = am[a]
            for i in range(n):
                if i == j:
                    continue
                Ai = A & ~(1 << i)
                d = (f[Ai | 1 << j] - f[Ai | 1 << j | 1 << i]) - (f[Ai] - f[Ai | 1 << i])
                if d:
                    key = (i, lab[i])
                    gain[key] += q * pr * d
                    if key not in active and gain[key] > 0:
                        st.append(key)
            am[a] = A | 1 << j
    V = (1 << n) - 1
    succB = sum((pr for (pr, _), m in zip(atoms, am) if m == V), F(0))
    succG = F(1)
    for i in range(n):
        succG *= sum((x for t, x in gm[i].items() if (i, t) in active), F(0))
    return succB, succG


def entropy(counter, total):
    return -sum((c / total) * math.log2(c / total) for c in counter.values() if c)


def tc_of(atoms, n):
    from collections import Counter
    J = Counter()
    Ms = [Counter() for _ in range(n)]
    tot = 0
    for pr, lab in atoms:
        x = pr
        J[lab] += x
        for i in range(n):
            Ms[i][lab[i]] += x
        tot += x
    hJ = -sum(float(v / tot) * math.log2(float(v / tot)) for v in J.values() if v)
    hM = [-sum(float(v / tot) * math.log2(float(v / tot)) for v in M.values() if v) for M in Ms]
    return sum(hM) - hJ


# ---------------------------------------------------------------- modes
def mode_struct():
    rng = random.Random(20261211)
    cnt = {"feas": 0, "infeas": 0, "part_feas": 0, "part_infeas": 0, "sym": 0, "gen": 0, "lp_full": 0, "lp_part": 0, "boundary": 0, "forest": 0, "net": 0}
    rec_pairs = 0
    t0 = time.time()
    for n in (2, 3, 4):
        reps = {2: 60, 3: 120, 4: 60}[n]
        for _ in range(reps):
            f, kind = gen_sym(rng, n)
            check(is_submod(f, (1 << n) - 1), "generator sym not submodular")
            lam = sym_checks(f, n)
            for r in (F(1, 1000), F(1, 7), F(1, 2), F(3)):
                cnt["forest"] += 1
                check(abs(forest_sum(lam, r, n) - forest_brute(lam, r, n)) < 1e-9, "Kruskal forest not maximal")
            cnt["sym"] += 1
            network_checks(rng, n); cnt["net"] += 1
        for _ in range({2: 80, 3: 150, 4: 60}[n]):
            f = gen_gen(rng, n)
            if not is_submod(f, (1 << n) - 1):
                continue
            cnt["gen"] += 1
            g = [rng.choice([F(1, 2), F(1), F(2)]) for _ in range(n)]
            r = rng.choice([F(1, 64), F(1, 8), F(1, 2), F(2)])
            b = [r * gi for gi in g]
            rho, blocks, s, c, lot, st = global_lottery(f, n, b)
            rec_pairs += st["pairs"]
            feas = all(rho[A] > 0 for A in range(1, 1 << n))
            check(feas == (blocks[0][1] > 0), "first level sign != feasibility")
            cnt["feas" if feas else "infeas"] += 1
            # full adoption LP: optimum equals first principal level s_1
            if n <= 4:
                t = lp_margin(f, n, b, F(1))
                cnt["lp_full"] += 1
                check(t == blocks[0][1], "LP full-adoption margin %s != s_1 %s" % (t, blocks[0][1]))
            # boundary: shift budgets so s_1 = 0 exactly
            bb = [bi - blocks[0][1] for bi in b]
            if all(x > 0 for x in bb):
                rho2 = rho_of(f, n, bb)
                check(min(rho2[A] for A in range(1, 1 << n)) == 0, "boundary shift did not hit zero")
                t2 = lp_margin(f, n, bb, F(1))
                check(t2 == 0, "boundary LP margin not zero")
                cnt["boundary"] += 1
            # partial target: feasibility iff rho > 0 at effective odds r/alpha
            if n <= 3 or rng.random() < 0.5:
                for alpha in (F(1, 2), F(1, 3), F(3, 4)):
                    bp = [x / alpha for x in b]
                    rp = rho_of(f, n, bp)
                    feasp = all(rp[A] > 0 for A in range(1, 1 << n))
                    tp = lp_margin(f, n, b, alpha)
                    cnt["lp_part"] += 1
                    cnt["part_feas" if feasp else "part_infeas"] += 1
                    check((tp > 0) == feasp, "partial feasibility mismatch alpha=%s lp=%s rho'=%s" % (alpha, tp, feasp))
            if time.time() - t0 > 100:
                break
    print("struct: cases", cnt, "split pairs checked", rec_pairs, "time %.1fs" % (time.time() - t0))


def compile_uniform(f, n, b, lot, Mmax):
    """label = base + rank in the drawn order; base uniform on 0..M-1.
    Funding as in the paper: G mass covers positive cost mass, crumbs, good-only label."""
    M = 1
    while M <= Mmax:
        cost = [dict() for _ in range(n)]
        for o, w in lot.items():
            pre = 0
            for rk, i in enumerate(o):
                ci = f[pre | 1 << i] - f[pre]
                pre |= 1 << i
                for base in range(M):
                    t = base + rk
                    cost[i][t] = cost[i].get(t, F(0)) + w * ci / M
        need = [sum((max(F(0), x) for x in cost[i].values()), F(0)) / b[i] for i in range(n)]
        if max(need) < 1:
            break
        M *= 2
    else:
        return None
    atoms = []
    for o, w in lot.items():
        for base in range(M):
            lab = [None] * n
            for rk, i in enumerate(o):
                lab[i] = base + rk
            atoms.append((w / M, tuple(lab)))
    gm = []
    for i in range(n):
        left = 1 - need[i]
        row = {t: max(F(0), x) / b[i] + left / (2 * len(cost[i])) for t, x in cost[i].items()}
        row["good"] = left / 2
        gm.append(row)
    return M, atoms, gm


def mode_sim():
    rng = random.Random(7)
    t0 = time.time()
    done = skipped = 0
    for trial in range(400):
        n = rng.choice([2, 3, 3, 4])
        f = gen_gen(rng, n)
        if not is_submod(f, (1 << n) - 1):
            continue
        g = [rng.choice([F(1, 2), F(1), F(2)]) for _ in range(n)]
        p = rng.choice([F(1, 3), F(1, 9), F(1, 33)])
        q = 1 - p
        r = p / q
        alpha = rng.choice([F(1), F(1), F(1, 2), F(1, 3)])
        bp = [r * gi / alpha for gi in g]
        rp = rho_of(f, n, bp)
        if not all(rp[A] > 0 for A in range(1, 1 << n)):
            continue
        rho, blocks, s, c, lot, st = global_lottery(f, n, bp)
        comp = compile_uniform(f, n, bp, lot, 512)
        if comp is None:
            skipped += 1
            continue
        M, atoms, gm = comp
        # partial: success atoms with prob alpha, one pure-B failure label per player
        atoms = [(pr * alpha, lab) for pr, lab in atoms]
        if alpha != 1:
            atoms.append((1 - alpha, tuple("fail" for _ in range(n))))
        sB, sG = least_eq(n, f, atoms, gm, p, q, g)
        check(sB >= alpha, "constructed experiment: P(all adopt|B)=%s < alpha=%s" % (sB, alpha))
        check(sG == 1, "constructed experiment: G adoption not certain")
        done += 1
        if time.time() - t0 > 100:
            break
    print("sim: experiments built and solved", done, "skipped (base > 512)", skipped, "time %.1fs" % (time.time() - t0))


def tree_experiment(f, n, p, A0, J=F(1)):
    """Section 4 construction as written (full adoption at odds p/(qJ))."""
    q = 1 - p
    r = p / (q * J)
    N = 1 << n
    lam = {(i, j): min(f[A] for A in range(N) if (A >> i & 1) and not (A >> j & 1)) for i, j in combinations(range(n), 2)}
    par = list(range(n))

    def fd(x):
        while par[x] != x:
            x = par[x]
        return x
    tree = []
    for e, w in sorted(lam.items(), key=lambda t: -t[1]):
        if w > 0 and fd(e[0]) != fd(e[1]):
            par[fd(e[0])] = fd(e[1])
            tree.append(e)
    comps = {}
    for i in range(n):
        comps.setdefault(fd(i), []).append(i)
    comp_laws = []   # per component: list of label dicts (equally likely)
    for root, mem in comps.items():
        if len(mem) == 1:
            comp_laws.append(([{mem[0]: 0}], None))
            continue
        ed = [e for e in tree if fd(e[0]) == root]
        W = max(lam[(i, j)] for i, j in combinations(sorted(mem), 2))
        K = max(1, math.ceil(W / r))
        L = [max(1, min(K, math.floor(W / lam[e]))) for e in ed]
        Mmod = 1 << len(ed)
        # root at mem[0]; paths
        adj = {i: [] for i in mem}
        for k, (i, j) in enumerate(ed):
            adj[i].append((j, k)); adj[j].append((i, k))
        path = {mem[0]: []}
        st = [mem[0]]
        while st:
            x = st.pop()
            for y, k in adj[x]:
                if y not in path:
                    path[y] = path[x] + [k]
                    st.append(y)
        jumps = [[s * (Mmod * l + (1 << k)) for l in range(1, L[k] + 1) for s in (-1, 1)] for k in range(len(ed))]
        offs = [[]]
        for jl in jumps:
            offs = [o + [z] for o in offs for z in jl]
        law = []
        for o in offs:
            rel = {i: sum(o[k] for k in path[i]) for i in mem}
            for d in range(1, A0 * K + 1):
                law.append({i: d + rel[i] for i in mem})
        comp_laws.append((law, (K, L, W)))
    # joint law (product over components), uniform atoms
    joint = [dict()]
    for law, _ in comp_laws:
        joint = [{**a, **b} for a in joint for b in law]
    pr = F(1, len(joint))
    atoms = [(pr, tuple(a[i] for i in range(n))) for a in joint]
    return lam, atoms, comp_laws, r


def fund_tree(f, n, atoms, r, gmin):
    """bad gain mass at each label in increasing-label order, then G funding (paper text)."""
    cost = [dict() for _ in range(n)]
    for pr, lab in atoms:
        for i in range(n):
            A = 0
            for k in range(n):
                if k != i and lab[k] < lab[i]:
                    A |= 1 << k
            gain = f[A] - f[A | 1 << i]
            cost[i][lab[i]] = cost[i].get(lab[i], F(0)) - pr * gain
    need = [sum((max(F(0), x) for x in cost[i].values()), F(0)) / (r * gmin) for i in range(n)]
    gm = []
    for i in range(n):
        left = 1 - need[i]
        row = {t: max(F(0), x) / (r * gmin) + left / (2 * len(cost[i])) for t, x in cost[i].items()}
        row["good"] = left / 2
        gm.append(row)
    return need, gm


def mode_tree():
    t0 = time.time()
    cases = []
    n3 = 3
    # chain 0-1-2 with weights 1 and w2, graph cut potential
    def graph(n, w):
        return [sum((x for (i, j), x in w.items() if (A >> i & 1) != (A >> j & 1)), F(0)) / 2 for A in range(1 << n)]
    for w2 in (F(1), F(1, 4)):
        for p in (F(1, 5), F(1, 9), F(1, 17), F(1, 33)):
            cases.append(("chain3 w=(1,%s)" % w2, 3, graph(3, {(0, 1): F(1), (1, 2): w2}), p, F(1)))
    four = [F(min(bin(A).count("1"), 4 - bin(A).count("1"))) for A in range(16)]
    for p in (F(1, 5), F(1, 9), F(1, 17)):
        cases.append(("min(|A|,4-|A|)", 4, four, p, F(1)))
    two_pairs = graph(4, {(0, 1): F(1), (2, 3): F(1, 2)})
    cases.append(("two components", 4, two_pairs, F(1, 9), F(1)))
    cases.append(("chain3 partial J=1/2", 3, graph(3, {(0, 1): F(1), (1, 2): F(1, 4)}), F(1, 9), F(1, 2)))
    print("tree: case | p | A0 | K,L | atoms | P(all|B) | P(all|G) | TC | J*F | TC-J*F | eq.(1) max ratio")
    for name, n, f, p, J in cases:
        q = 1 - p
        A0 = 1
        while True:
            lam, atoms, comp, r = tree_experiment(f, n, p, A0, J)
            need, gm = fund_tree(f, n, atoms, r, F(1))
            if max(need) < F(1, 2):
                break
            A0 *= 2
            if A0 > 64:
                break
        if max(need) >= F(1, 2):
            print("  %s p=%s: funding below 1/2 not reached by A0=64" % (name, p))
            continue
        full = [(pr * J, lab) for pr, lab in atoms]
        if J != 1:
            full.append((1 - J, tuple("fail" for _ in range(n))))
        sB, sG = least_eq(n, f, full, gm, p, q, [F(1)] * n)
        tc = J * tc_of(atoms, n)            # within-success TC weighted by J
        if J != 1:
            tc = tc_of(full, n)              # exact TC of the whole B law
        fs = J * forest_sum(lam, r, n)
        # eq.(1): at every cutoff x, P_B(exactly one of i,j has label <= x) <= p n g+/(q lambda)
        worst = 0.0
        labs = sorted({lab[i] for _, lab in atoms for i in range(n)})
        for (i, j), lv in lam.items():
            if lv <= 0:
                continue
            for x in labs[:: max(1, len(labs) // 200)]:
                pr1 = sum((pr for pr, lab in atoms if (lab[i] <= x) != (lab[j] <= x)), F(0)) * J
                worst = max(worst, float(pr1 / (p * n / (q * lv))))
        check(sB >= J and sG == 1, "Section 4 experiment fails least-equilibrium target")
        Ks = [c[1][:2] if c[1] else None for c in comp]
        print("  %s | %s | %d | %s | %d | %s | %s | %.3f | %.3f | %.3f | %.4f" % (
            name, p, A0, Ks, len(atoms), sB, sG, tc, fs, tc - fs, worst))
        check(worst <= 1, "eq.(1) violated")
        if time.time() - t0 > 110:
            print("  time budget reached")
            break
    print("tree time %.1fs" % (time.time() - t0))


if __name__ == "__main__":
    mode = sys.argv[1] if len(sys.argv) > 1 else "struct"
    {"struct": mode_struct, "sim": mode_sim, "tree": mode_tree}[mode]()
    print("FAILURES:", len(FAIL))
    for m in sorted(set(FAIL)):
        print("  ", m, "x", FAIL.count(m))
