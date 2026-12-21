# The Cost of Private Correlation in Coordination Games

Tohid Atashbar. Version v1.0, 11 December 2026. Not yet peer reviewed.

Archived on Zenodo: https://doi.org/10.5281/zenodo.25107860 (all versions). Version 1.0: https://doi.org/10.5281/zenodo.25107861 .

## What this is

A paper (`paper/private_correlation.pdf`, with its LaTeX source `paper/private_correlation.tex`) and the
programs that check its constructions on finite instances, with their saved outputs.

- `paper/`: the paper and its source.
- `code/`: four Python programs and `README.md`, which describes every program.
- `code/outputs/`: the saved output of each program.

## The question

A designer who sees the payoff state sends private messages to the players of a binary-action coordination game,
and the players coordinate in the least equilibrium. When favorable news is rare, full adoption needs messages
that are dependent across players. This paper measures how much: the cost is the total correlation of the
private messages conditional on the state, in bits, and the question is its smallest value over all experiments
that reach a target probability of full adoption.

## What is in the paper

1. Sharp dependence cost for symmetric costs (Theorem 1). With a normalized symmetric submodular bad-state
   potential, the least cost of full adoption with probability at least J is J times a forest sum at odds
   p/(qJ), up to a bounded term: the forest sum adds log2+(lambda_ij / r) over a maximum spanning forest of the
   separating costs lambda_ij. For fixed interactions a connected group of m players costs
   (m-1) log2(1/p) + O(1) bits. Free public disclosure does not lower the cost when it is measured conditional on
   the disclosure.
2. General submodular costs (Theorem 4). With constant positive good-state gains, full adoption is feasible
   exactly when every nonempty set of players passes a subset test. A principal partition then groups the
   players by their incentive slack, and the cost is the sum over groups of forest sums at the odds plus the
   group's slack level, up to a bounded term that stays uniform as the feasibility margin vanishes.
3. Partial success (Theorem 5). For a target probability alpha, feasibility and cost are those of full adoption
   at the odds divided by alpha, with the cost multiplied by alpha.
4. Balance without symmetry (Theorem 6). Theorem 1 holds for every submodular potential that is nonnegative and
   zero at the full set, with separating costs taken in either direction.

## What is known and is used as such

The exact feasibility test of Theorems 4 and 5 is, for these payoffs, the strict sequential obedience condition
of Morris, Oyama and Takahashi (2024), in the potential form of their Proposition A.2; their Theorem A.1 also
gives sufficiency. Their implementing type space adds each player's rank in a drawn order to a common counter,
and the constructions of the paper refine this device with tree offsets. What the paper adds is the dependence
cost. Also used: the tree inequality for total correlation (Chow and Liu, 1968), the minimum-cut tree facts
(Gomory and Hu, 1961; Cheng and Hu, 1991) and the principal partition of a submodular function (Fujishige, 1980
and 2009); total correlation is due to Watanabe (1960). Label cardinality, finite implementation, the value of
message capacity and expected communication are studied in four companion texts by the same author (Zenodo,
2026; DOIs 10.5281/zenodo.25105024, 10.5281/zenodo.25105734, 10.5281/zenodo.25105799 and
10.5281/zenodo.25105864).

## Limits

- Binary actions and two states. Theorems 4 and 5 assume constant good-state gains; only Theorems 1 and 6 allow
  interactive ones.
- The constants in the O(1) terms are not computed; in Theorems 4 and 5 they depend on a bound on the payoffs.
  For unbalanced potentials the cost can stay bounded as p shrinks.
- The lower bounds, the rank agreement lemma, the public-signal versions and the smoothed labels of Section 5 rest
  on the proofs alone. No program tests a lower bound as a statement about all experiments; the linear programs
  in `check_independent.py` test only the necessary conditions that the proofs use; good-state gains are tested
  only at their lower bound.
- `check_network_construction.py`, `check_submodular_example.py` and `check_principal_partition.py` report
  support bounds on total correlation, not its value. The first builds its tree from the edge weights rather than
  from the separating costs; the third uses a uniform base plus the rank in the drawn order instead of the
  smoothed labels of Section 5.
- The checks share the limits of AI-assisted checking. The results have not yet been peer reviewed.

## How to check

The programs need Python 3 and use only the standard library; probabilities, incentives and least equilibria are
computed in exact rational arithmetic, and `check_independent.py` uses floating point only for logarithms. Run
every command from the folder `code/`:

- `python3 -I check_network_construction.py` (about a second): the tree-offset experiment of Section 4 on a
  four-player network and a three-player weak-edge family.
- `python3 -I check_submodular_example.py` (about a second): the same experiment for the nonpairwise potential
  min(|A|, 4-|A|) on four players.
- `python3 -I check_principal_partition.py` (about a second): the slack blocks, base vectors and directed-cut
  recursion of Section 5 for two fixtures, a zero-margin control and a half-success target.
- `python3 -I check_independent.py struct` (about 30 seconds), `... sim` (about 10 seconds) and `... tree`
  (about 15 seconds): a separate program written from the statements of the paper; run the modes one at a time.

`code/README.md` says what each program checks and what it does not check. The saved outputs are in
`code/outputs/`.

To build the paper, run `pdflatex private_correlation.tex` three times in `paper/`. The reference list is written
out in the source, so no bibliography program is needed.

## How this work was carried out

The modeling work in this paper was carried out by the author with the use of two AI systems, Astra 6.2 (OpenAI)
and Claude Fable 5.2 (Anthropic), inside his own AI modeling tool, Economic Modeling Studio ("The Studio"),
https://github.com/tatashbar/Economic-Modeling-Studio, under the author's direction and step-by-step guidance;
the results and proofs were obtained mainly with Astra 6.2; Claude Fable 5.2 was used for further checks and
corrections. See the section of that name in the paper. The author has read the statements of the results and followed the overall structure of the proofs, but has not checked every argument line by line. The line-by-line verification was delegated to a second AI system, Claude Fable 5.2, which checked the arguments separately and corrected them where needed. The author is responsible for the content and for any
errors.

The views expressed are those of the author and do not necessarily represent the views of the IMF, its Executive
Board, or IMF management.

## Licence

Paper, saved outputs and text: CC BY 4.0. Programs: MIT License. See `LICENSE`.

## How to cite

Atashbar, T. (2026). *The Cost of Private Correlation in Coordination Games.* Version 1.0, 11 December 2026. https://doi.org/10.5281/zenodo.25107860 (all versions); https://github.com/tatashbar/private-correlation-cost-coordination-games.

> This repository is part of the **experiments** I run in [my AI Studio](https://github.com/tatashbar/Economic-Modeling-Studio) using different AI models. I choose each problem, propose an approach, and guide the work step by step. I follow the main reasoning and decide whether to accept it, reject it, or suggest an alternative. I generally review the text and code at a high level, looking more closely when needed. So if you ask me about a specific detail later, I'll probably need to revisit it to refresh my memory. Any errors are mine. The results have not yet been peer reviewed.
