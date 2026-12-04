# Exact output checks for the short line-gate experiment

The gate fixes the primary LP's column strategy and searches the closed segment between the tested row strategy and the primary dual feedback. It intersects the row-regret constraint and one column-regret constraint per pure column. All these inequalities are affine in the single mixing parameter. The implementation chooses the left endpoint of the feasible interval. It adds no LP and changes no update on failure.

The gate follows the original primary exit and precedes the pure-column and reference exits. The file `run.py` uses the existing two security LPs, HiGHS basic primal and dual solutions, and the same rational reconstruction on a denominator of $10^{12}$ as the native harness. Each returned strategy pair is accepted only after exact rational evaluation on the original input. Floating-point choices of an LP optimum can affect the path through the schedule.

## Reproduce

Use the same inputs and numerical dependencies as the adjacent native solver. From the parent short-horizon directory run

```text
python -B linebench/run.py
python -B linebench/replay.py
```

The first command regenerates `certificates.json` and `summary.json`. The second command reads the saved strategy pairs and checks both players' pure deviations and both simplex conditions using rational arithmetic. The experiment used NumPy 2.5.5 and SciPy 1.18.1. The line feasibility routine is in `../obstruction/segment.py`. The runs use the same 597 games as the native benchmark, two designed games in `../obstruction/` and `../halfcycle/`, and 64 additional deterministic perturbations. These perturbations, rounded to a 1/10000 payoff grid with fixed seed 400319835, are local stress checks rather than a population sample.

| Input set | Security-minimizer pair | Fix row 1, optimize column | Line-augmented schedule |
| --- | ---: | ---: | ---: |
| Base panel (597) | 406 | 431 | 597 |
| Slow three-action game and seven-by-six cycle (2) | 2 | 0 | 2 |
| Local perturbations (64) | 64 | 0 | 64 |

The security control tests the actual regrets of the two minimizers regardless of the security values and costs two LPs. The fixed-row control uses a single ordinary LP minimizing maximum regret against the original first row. On the base panel the augmented schedule stops at initialization in 14 cases and in round one in all other cases. Its 445 primary exits, 124 segment exits, and 14 pure-column exits each use a total of three LPs including initialization. Of the 124 segment exits, the native algorithm in its first round would have stopped at a pure column in 36, used a second LP in 85, and failed all three tests in three. The two simple controls both missed the target on 66 cases; 50 of these stopped at the line gate.

The independently seeded perturbation cases also satisfy the simple security-pair control. They show that the line certificate survives local perturbation in these examples. They do not establish an all-input upper bound on the number of LPs.
