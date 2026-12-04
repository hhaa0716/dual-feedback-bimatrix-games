# How much history repairs the nine-row orbit?

Take the single-branch half-step run of Appendix N on its 9-by-8 game at
`s = 3967/20000`. Index the eight ordinary actions from 0; the ninth physical
row projects to a mixture of these actions. Write `x_t,q_t,y_t` for the
projected center, optimal dual row feedback and optimal primary column in
round `t=0,1,...`. Appendix N forces `q_t=e_(t+1)` and
`y_t=w e_t+(1-w)e_(t+4)`, with cyclic indices and `w=65171/120200` in the
unrounded run. The new exits below preserve the original trajectory on failure.
All tests evaluate both players' full regrets on the original payoff matrices.

| Candidates available | Shortest successful window | Explicit test |
| --- | ---: | --- |
| Separate arbitrary mixtures of dual rows and primary columns | 4 | `(q0+q3)/2, (y0+y1)/2` |
| Same arbitrary weights on the two histories | 4 | weights `(3,2,1,4)/10` on both |
| Equal weights on the two histories | 5 | uniform averages |
| Arbitrary mixture of dual rows, latest primary column fixed | 5 | average the five dual rows |
| Dual rows and current center, latest column fixed | 4 | row `(q0+q3+3x3)/5` |
| Dual rows and all previous centers, latest column fixed | 2 | row `(2x0+q1)/3` |
| Equal averages of centers and columns | 2 | average each of the two histories |

At length four the first test in the table gives regrets
`1020763/9616000` and `1293841/9616000` (about 0.10615, 0.13455). It requires
no new LP. Charging two security LPs, one primary in the current round, and
both LPs in each previous round gives 9 LPs. The two-round and five-round
tests cost 5 and 11 LPs under the same accounting. All displayed tests can
be defined without access to the orbit labels by keeping the indicated
chronological records and checking exact regret. At length eight the two
unrounded equal averages give the ordinary uniform pair, an exact equilibrium.

Here is the lower bound for the first two lines. Let `x` be any mixture of
`q0,q1,q2`. For the three column strategies `y0,y1,y2` respectively use
deviations `(e2+e3)/2, e2, e2`. On all three row vertices the minimum
deviation advantages for the respective columns are

    8029/30050, 1045551/3005000, 495261/2404000.

Each exceeds `s`. The same bounds therefore hold at every allowed `x`.
The payoff of the best column against this fixed `x` dominates all three
deviation payoffs. Subtracting the affine utility of any mixture of the
three historical columns still leaves more than `s` regret. Four observations
are sufficient using either of the displayed weights. Cyclic symmetry allows
any starting phase.

For four dual rows and latest column `y3`, deviation `(e2+2e3+e4)/4` has
advantage at least `1264727/6010000>s` at all four vertices. The equal-average
test at length five succeeds. If the newest center is also available, for
`k=1,2,3` deviation `e_(k-1)` against `y_(k-1)` has advantage at least
`9701289/48080000>s` on all `k` dual rows and the newest center. The
length-four witness is given in the table. The other finite threshold checks
are direct substitutions in the two regret formulas.

All strict tests defining the listed shortest windows persist for sufficiently
fine rounding. In the neighborhood proved in Appendix N, the ordinary dual
feedback is unchanged, the primary mixing weight differs by at most 0.0002,
and the projected center has total variation distance at most 0.000005 from
its ideal phase. For row and column perturbations of total variations
`a,b`, row regret changes by at most `a+2b`, and column regret changes by at
most `2a+b`: each expected payoff lies in [0,1] and the best-response payoff
varies by at most the opponent's total variation. The one-deviation lower
bounds satisfy the corresponding estimate as well. In all comparisons at
the thresholds the certified margin exceeds 0.0005. Exact equality at zero
after full period averaging is asserted for the ideal orbit.

**Control.** This game is easy to solve by a different use of the first
security LP. The ordinary cyclic matrix R is invertible and the average
payoff of each row and each column is `421/800`. Every optimal security row
therefore projects to the uniform ordinary row. Every dual optimum y must
satisfy `Ry=(421/800)1` since every component is at most `421/800` and their
mean equals it. Thus y is uniform. The ordinary matrix C is cyclic as well,
so the security primal and dual together are an exact equilibrium of the
bimatrix game, available in one LP. An implementation that always computes
both initialization LPs before testing it spends two. The security row
already paired with the first primary y also gives a certificate, of regrets
`1942361/12020000,0`. This example separates **which histories or gates an
algorithm actually uses**. It gives no unrestricted LP lower bound.

Run `python -B verify_windows.py` for the exact regret and separation
certificates in `windows.json`. Use `--game path/to/game.json` to compare the
physical input to the published fixture. With the numerical dependencies of
the 03A repository installed, `python -B replay_solver.py path/to/repository`
reads its actual physical matrix, solves both LPs in each of eight rounds,
and recomputes candidate regrets with exact fractions. Its saved output is
`numerical-replay.json`. The game and theorem of Appendix N are prerequisites
for identifying the ideal trajectory; the exact window checker uses only
Python's standard library.
