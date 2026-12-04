# Short schedules at additive regret 0.19835

The line test fixes the primary LP's column strategy and searches the row segment joining the current strategy to its dual feedback. Checking the resulting interval uses rational arithmetic and adds zero LP calls. The two security LPs count toward every total below. The target for each player's unilateral regret is exactly (3967/20000).

| Test | Result | Scope |
| --- | --- | --- |
| Native exits, one half-step branch | 594/597 certified by round one, all 597 by round two (at most five LPs) | The specified base panel |
| With the line test | 597/597 certified within three LPs, including 124 line exits | The same base panel |
| Designed examples | On the 3×3 game the line test reaches equality; on the 9×8 game even the added test can fail forever | The branch rules and initialization in the proofs |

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

The first example returns a certificate. The middle command uses only the standard library. The last example exhausts eight LP calls on the default one-branch, half-step schedule. The program can also accept `--branches` and a rational `--step`.

To regenerate the saved matrix fixtures, original short-schedule records, and line/control records, use the following commands. The two benchmark commands overwrite their respective results. Solver times can vary between runs.

```text
python -B short-horizon/build_inputs.py
python -B short-horizon/bench.py
python -B short-horizon/linebench/run.py
python -B short-horizon/verify.py
```

The benchmark generator, seeds, rounding rule, LP tie handling and counts are documented in [the native protocol](benchmark_notes.txt) and [the line comparison](linebench/README.md). The designed examples include [the slow 3×3 family calculation](obstruction/slow_anchor_proof.txt), [the 5×4 game with additional preliminary checks](obstruction/robust_slow_proof.txt), [the native 7×6 half-step orbit](halfcycle/proof.txt) and [the 9×8 line-resistant orbit](linebench/linecounter/proof.txt).

## 中文阅读说明

本文的短时域试验考察达到双边单方遗憾上限 (3967/20000=0.19835) 所需的 LP 次数。新检查固定主 LP 的列策略，在当前行策略与对偶反馈的连线上求可行区间，不增加 LP。初始化的两个 LP 均计入总数。在同一组 597 个输入上，原生单分支半步长规则在两轮、至多五次 LP 内全部达标；加入线段检查后，全部在三次 LP 内达标，其中 124 个在线段处退出，只有 3 个原本首轮所有检查均失败。9×8 例证明某些输入可使该单分支规则一直无法达标；任意输入的 0.19835 保证仍由论文中的长时域算法给出。

在仓库根目录运行上面的 `verify.py` 即可用 Python 标准库按原始矩阵逐项核对策略与偏离收益，并复核反例证明中的有理数计算。自行求解新输入或重跑数值 LP 时，再安装上面指定的 NumPy 和 SciPy。保存的证书在其他环境仍可精确验算。额外的 64 个扰动输入使用固定种子，属于局部压力测试。这一目录的新增结果包含书面证明、独立有理数复核和有限样本实验。
