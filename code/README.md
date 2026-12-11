# Code

Four self-contained Python 3 programs. They use only the standard library. Probabilities, incentives, least equilibria and signal laws are computed in exact rational arithmetic (`fractions.Fraction`); `check_independent.py` uses floating point only for logarithms. No program reads or writes data files and none uses the network. The saved output of each program is in `outputs/`; the first line of each file is the command and the last three lines are the timing reported by the shell.

The asymptotic statements of the paper are established by its proofs. The programs check finite instances of the constructions. No program checks a lower bound as a statement about all experiments, Lemma 2 (rank agreement), the forest formula as a value of total correlation in the first three programs, or the public-signal versions.

Run times below were measured with Python 3.11 on a Windows 11 machine. Run every command from this folder.

To compare a new run with a saved output, drop the first line and the last three lines of the saved file. All differences should then be empty, except the times printed by `check_independent.py`. On Windows the outputs end lines with CRLF; use `diff -u --strip-trailing-cr`.

## check_network_construction.py

Command: `python3 -I check_network_construction.py` (about a second).

What it checks: the tree-offset experiment of Section 4 for pairwise weighted networks, on one four-player graph and on a three-player weak-edge family at m = 4, 8, 16. For every order and prefix, the sum of bad-state gains equals minus the cut value. The tree is a maximum spanning tree on the edge weights, and K and the jump lengths L_f are computed from the edge weights, not from the separating costs. It checks the jump labels, the injectivity of the offsets and the residue separator; for each edge, the order flip and an L1 bound on the signed gain mass by the translation distance; the exact bad-state gain at every label, compared with a direct enumeration of the joint atoms in the three small cases; good-state funding at the lower gain, strict activation in increasing label order, and one altered chart without funding, which is rejected. For the weak-edge family it checks K = m, L = (1, m) and a forest product of m.

What it does not check: the total correlation itself (it prints support bounds on 2^TC only); the cluster functions of Section 4.1 (the bound is checked edge by edge); good-state gains above the lower bound g_-, which is the worst case; any lower bound.

Last line of output: `All exact finite-construction checks passed.`

## check_submodular_example.py

Command: `python3 -I check_submodular_example.py` (about a second).

What it checks: the potential phi(A) = min(|A|, 4-|A|) on four players with p = 1/9: normalization, symmetry and submodularity; the six separating costs (all 1); the nonpairwise increments (0, 2, 0); the prefix identity and the antithetic ranks over all 24 orders. It builds the experiment of Section 4 with a star tree, L_f = 1 and 256 base dates, and checks the exact bad-state gain at each label, funding at good-state gain 1, and strict activation in label order.

What it does not check: the total correlation itself (support bounds on 2^TC only); any lower bound.

Last line of output: `All exact finite submodular-construction checks passed.`

## check_principal_partition.py

Command: `python3 -I check_principal_partition.py` (about a second).

What it checks: two fixtures, a nonsymmetric balanced directed-cut potential and a signed unbalanced potential near the strict feasibility boundary. For each: rho, the principal slack blocks and levels, closure of the minimizers under union, strictly increasing levels, s in the base of rho, c in the base of phi, psi balanced and submodular; the directed min-cut recursion of Section 5 with reverse probability m/(m+M_0), with exact zero mean of the recursive costs; and the global order mean equal to c. It also checks strict activation for a signal law made of a uniform base plus the rank in the drawn order. This is simpler than the smoothed labels of the paper (no jitter, no displacement, no geometric seed). It includes a zero-margin control, where lowered budgets make one subset test hold with equality so that the strict criterion rejects. It also includes a half-success target whose subset tests hold at the effective odds and fail for full adoption at the original odds. For that target the program checks the subset tests and the revealed failure branch only.

What it does not check: the smoothed labels of Section 5; any entropy; it does not build the success branch of the half-success target, and it does not show that no experiment succeeds at zero margin.

Last line of output: `All exact finite principal-partition checks passed.`

## check_independent.py

Commands, run one at a time: `python3 -I check_independent.py struct` (about 30 seconds), `python3 -I check_independent.py sim` (about 10 seconds), `python3 -I check_independent.py tree` (about 15 seconds). Saved outputs: `check_independent_struct.txt`, `check_independent_sim.txt`, `check_independent_tree.txt`.

Written from the statements of the paper only; it shares no code with the other three programs. Random cases are drawn with fixed seeds.

What it checks:

- `struct`: 240 symmetric potentials (graph cuts, hypergraph cuts, min(|A|, n-|A|) and mixtures) and 290 general submodular potentials (directed cuts, signed modular terms, cardinality and coverage terms; signed, unbalanced and asymmetric) on n = 2, 3, 4 players. For the general ones: the principal partition of Section 5 (closure under union, increasing levels, s(S_j) = rho(S_j), s <= rho, c <= phi with equality at V and at the sets H_j, bounds on c_i, psi_j submodular, nonnegative and zero at both ends); an exact simplex linear program over lotteries of activation orders whose optimum equals the first principal level in all 290 cases (195 feasible, 95 infeasible), with margin exactly 0 in 118 further boundary cases made by lowering every budget by the first level; at targets alpha = 1/2, 1/3, 3/4, the same program over lotteries of active sets and orders agrees with the subset tests at effective odds in all 792 cases; and the claims of the directed-cut recursion on 659 split pairs. For the symmetric ones: the ultrametric inequality, Lemma 3, the cluster increments, Kruskal against a brute-force maximum forest (960 tests) and the network comparison of separating costs with bottleneck weights (240 tests).
- `sim`: 257 explicit experiments (n = 2 to 4, p = 1/3, 1/9, 1/33) built from the order lottery of Section 5 with a uniform base plus rank, the funding of the paper, crumbs and a good-only label, and for alpha < 1 a pure-B failure label. The least equilibrium is computed directly from all-low, without a witness order; in every case the target is reached in B and adoption in G is certain.
- `tree`: the experiment of Section 4 exactly as written (maximum spanning tree on the separating costs, K, L_f, the uniform seed and the jumps), with the least equilibrium computed directly, the exact total correlation and condition (1) checked at every cutoff, in 13 runs on five examples. Total correlation minus the forest sum stays bounded and falls slowly as p falls.

What it does not check: the lower bounds as statements about all experiments (the linear programs test the necessary conditions used by the proofs); Lemma 2; the geometric-seed labels of Section 5; the public-signal versions; interactive good-state gains (only constant gains).

Last line of output: `FAILURES: 0`.
