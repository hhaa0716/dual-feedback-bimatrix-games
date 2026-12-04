# Short schedules at additive regret 0.19835

The line test fixes the primary LP's column strategy and searches the row segment joining the current strategy to its dual feedback. Checking the resulting interval uses rational arithmetic and adds zero LP calls. The two security LPs count toward every total below. The target for each player's unilateral regret is exactly (3967/20000).

| Test | Result | Scope |
| --- | --- | --- |
| Native exits, one half-step branch | 594/597 certified by round one, all 597 by round two (at most five LPs) | The specified base panel |
| With the line test | 597/597 certified within three LPs, including 124 line exits | The same base panel |
| Designed examples, line test only | The 3×3 game reaches equality; the one-branch half-step schedule can cycle forever on the 9×8 game | The branch rules and initialization in the proofs |
| Four-round midpoint check | The 9×8 game stops in round four after nine LPs | Exact output verification on this orbit |
| Two feedbacks and a fresh pure column | The 11×10 game stops in round two after five LPs | Original primary outputs alone fail over this entire orbit |
| Same-round reference primal and dual | A 5×4 example and the 11×10 game both stop after four LPs | The two tested inputs |

On the base panel the other exits of the augmented half-step schedule are 14 at initialization, 445 at the primary LP and 14 at a pure column. Only three of the 124 line exits had missed every native first-round test. Ordinary LP calls use floating point; all reported successes are verified on the input payoff matrices with exact fractions. A different optimal primal or dual choice can change the run. For general inputs the paper's theorem uses its longer schedule. A short run can exhaust its budget and return no certificate.

## Check the results

From the root of a clean checkout, run

```text
python -B short-horizon/verify.py
```

Python's standard library suffices. The checker verifies 610 saved native outputs, the accounting of eight native runs that hit their cap, and 1,480 distinct saved profiles (deduplicated per game) on 663 games from the line comparison and controls. It also checks the exact arithmetic used in the designed examples. The 663 games comprise the 597 base games, two designed games and 64 fixed perturbations. Counts describe those inputs. Read the analytic arguments alongside the arithmetic checks.

## Try a new game or regenerate the experiments

Use Python 3.12 with NumPy 2.5.5 and SciPy 1.18.1 to reproduce the recorded LP choices. The shared weighted LP routine lives in `experiments/ts-postprocessing/lp/paper_lp.py`. The CLI reads JSON with two rectangular matrices named `R` and `C`. Entries can be numbers or strings such as `"2/3"`. For example, from the repository root run

```text
python -B short-horizon/solve_game.py short-horizon/halfcycle/game.json --max-lps 3 --output result.json
python -B short-horizon/solve_game.py short-horizon/halfcycle/game.json --verify result.json
python -B short-horizon/solve_game.py short-horizon/linebench/linecounter/game.json --max-lps 8
```

The first example returns a certificate. The middle command uses only the standard library. The last example exhausts eight LP calls on the default one-branch, half-step schedule. The program also accepts `--branches`, a rational `--step` and `--history-window` (default 4, 0 disables the history check).

### Combining recent feedback

On the nine-row example, raising the cap by one lets the solver use the primary LP from round four:

```text
python -B short-horizon/solve_game.py short-horizon/linebench/linecounter/game.json --max-lps 9 --output history-result.json
python -B short-horizon/solve_game.py short-horizon/linebench/linecounter/game.json --verify history-result.json
python -B short-horizon/history/replay_history.py --repo .
```

After the existing primary, segment and pure-column tests fail, the program retains the primary LP's column strategy and its dual row feedback. Starting at the second round it tries every midpoint of two retained row feedbacks with every midpoint of two retained column strategies. The indices on each side may differ, and repetition includes individual strategies. With four rounds there are at most 100 pairs; each is checked by rational arithmetic, with zero additional LP calls. The JSON lists the two contributing rounds on each side in original player order, starting at 1. An unsuccessful check leaves the reference LP and filter updates available under the remaining budget.

On the Appendix N orbit even arbitrary separate weights on the first three row and column histories fail. Four rounds suffice with the midpoint rule. This game also has a simple equilibrium supplied by the primal and dual of the row security LP. Nine LPs measure this particular sequence of tests. The [exact window certificates and proof](history/proof.md) and [eight-round numerical replay](history/numerical-replay.json) explain the scope. The original 597-game panel stops before any history check can fire. The archived line-only comparison can still be regenerated by the commands below.

### Searching outside the primary column history

In the 11×10 example, one pure column improves the column player's payoff by at least 11437/54100 on *every* independently weighted pair of unrounded primary histories. The switch `--fresh-columns` searches all original pure columns against the whole segment joining the most recent two row feedbacks. It works independently of `--history-window`. For an oriented m×n game this costs O(mn + n log n) rational arithmetic operations per such search and no additional LP. A shared upper envelope gives the best column payoff at each point of the segment. The option is off by default.

```text
python -B short-horizon/solve_game.py short-horizon/history/guard/game.json --max-lps 5 --history-window 0 --fresh-columns --output guard-result.json
python -B short-horizon/solve_game.py short-horizon/history/guard/game.json --verify guard-result.json
python -B short-horizon/history/guard/replay_fresh_columns.py --repo .
```

With only the fresh-column scan enabled, four calls exhaust the budget. At call five the scan finds pure column 8 (zero-based) and assigns 93/107 to the second feedback, giving regrets 0 and 847/5350. Testing all 110 pure pairs fails on this game. The [construction](history/guard/proof.txt) and [pure-column scan](history/guard/pure-column-check.md) give the exact calculations.

### Two uses of the reference LP

The two following switches are independent and off by default. Both use LP results already paid for. On the same 11×10 input:

| Switch | Historical information used | First successful LP count |
| --- | --- | ---: |
| `--reference-pair` | Within one round, average the primary and the reference dual row feedback; keep the reference LP's primal column | 4 |
| `--fresh-columns` | Keep the most recent two primary row feedbacks; allow all pure columns | 5 |
| `--reference-history` | Average the latest two primary dual row feedbacks; mix the two corresponding reference primal columns | 6 |

With `--reference-pair`, the two exact regrets are 21/200 and 29/200. The same switch certifies the [5×4 example](history/row-pool/proof.txt) at call four. For `--reference-history`, the five-call prefix allows only two primary row feedbacks, two primary columns and one reference column. Ordinary column 2 gains at least 21/100 at every one of these six vertex pairs. At call six the program computes the entire interval of feasible column weights and uses its midpoint. Its regrets are 55453/285000 and 41611/212500. The simple reference weights 5/8 and 3/8 also work, giving regrets 631/3200 and 621/3200. With multiple switches enabled, the first successful test returns. No practical all-input LP limit has been proved. [Prefix proof](history/guard/proof.md) · [Four-call certificate](history/guard/secondary_feedback.py)

```text
python -B short-horizon/solve_game.py short-horizon/history/guard/game.json --max-lps 4 --reference-pair
python -B short-horizon/solve_game.py short-horizon/history/guard/game.json --max-lps 6 --reference-history
python -B short-horizon/solve_game.py short-horizon/history/row-pool/game.json --max-lps 4 --reference-pair
python -B short-horizon/history/guard/replay_fresh_columns.py --repo . --also-reference
```

To regenerate the saved matrix fixtures, original short-schedule records, and line/control records, use the following commands. The two benchmark commands overwrite their respective results. Solver times can vary between runs.

```text
python -B short-horizon/build_inputs.py
python -B short-horizon/bench.py
python -B short-horizon/linebench/run.py
python -B short-horizon/verify.py
```

The benchmark generator, seeds, rounding rule, LP tie handling and counts are documented in [the native protocol](benchmark_notes.txt) and [the line comparison](linebench/README.md). The designed examples include [the slow 3×3 family calculation](obstruction/slow_anchor_proof.txt), [the 5×4 game with additional preliminary checks](obstruction/robust_slow_proof.txt), [the native 7×6 half-step orbit](halfcycle/proof.txt) and [the 9×8 line-resistant orbit](linebench/linecounter/proof.txt).

## 中文阅读说明

在十一行十列的例子上，历次主 LP 的行反馈与列策略即使全部保留、两侧独立任意混合，也不能达标。三种额外检查各自独立。启用 `--reference-pair`，将同轮主 LP 和参考 LP 的两份行反馈均分，再配上参考 LP 的列策略，第四次 LP 后双方遗憾为 21/200 和 29/200。启用 `--fresh-columns`，将连续两轮的主行反馈与任意原始纯列搭配，第五次 LP 后双方遗憾为 0 和 847/5350。启用 `--reference-history`，只取主行反馈的中点与连续两次参考 LP 的列解配对，第六次 LP 可以自动求出可行混合区间。若行只取主反馈、列只取主与参考的原始列解，第五次 LP 后任意混合皆失败。

公开求解器默认保留最近四轮主 LP 的行反馈与列策略，从第二轮起分别尝试两项的等权混合。每个候选都检验双方在原矩阵上的全部纯偏离。上述九行八列博弈在第九次 LP 后通过；八次预算会先耗尽。若只允许使用历次反馈行和主 LP 的列策略，任取前三轮的两组混合权重都不能达标。这个例子也能直接用行安全 LP 的原、对偶解得到精确均衡。参数 `--history-window 0` 可以关闭跨轮检查。

单轮线段检查固定主 LP 的列策略，在当前行策略与对偶反馈的连线上求可行区间，不增加 LP。初始化的两个 LP 均计入总数。在同一组 597 个输入上，原生单分支半步长规则在两轮、至多五次 LP 内全部达标。加入单轮线段检查后，全部在三次 LP 内达标，其中 124 个在线段处退出，3 个原本首轮所有检查均失败。对九行八列例，关闭历史检查后的单分支半步长调度会永久循环。论文中的长时域算法给出了任意输入的 0.19835 保证。

在仓库根目录运行上面的 `verify.py` 即可用 Python 标准库按原始矩阵逐项核对策略与偏离收益，并复核反例证明中的有理数计算。自行求解新输入或重跑数值 LP 时，再安装上面指定的 NumPy 和 SciPy。保存的证书在其他环境仍可精确验算。额外的 64 个扰动输入使用固定种子，属于局部压力测试。这一目录的新增结果包含书面证明、独立有理数复核和有限样本实验。
