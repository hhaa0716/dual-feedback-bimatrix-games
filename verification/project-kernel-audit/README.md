# Kernel replay of the 0.19835 project

Lean 4.33.1 replayed the compiled declarations of the project against its 59 direct external imports. The project has two roots. The all-games bound imports 406 project modules including its own root, and the quarter-corner obstruction imports 6. They share 3, giving 409 distinct modules. The replay used the objects from the final integration build. Their SHA-256 digests are recorded in the published [final object receipts](../../formalization-19835/audit/receipts.json). The source hashes and import graph are in the [frozen closure](../../formalization-19835/closure.json).

| Project-wide count | Result |
| --- | ---: |
| Distinct declarations submitted together | 18,326 |
| Eligible declarations checked by Lean's replay procedure | 18,310 |
| `partial` declarations skipped by that procedure | 16 |
| `unsafe` declarations in the project census | 0 |
| Duplicate theorem records with identical types and proofs, merged before submission | 26 |

The 902 native decisions used by the all-games theorem enter the kernel as axiom declarations. The replay checks deductions using them and retains the original trust in the numerical evaluations. The paper's independent interval certificates and the direct evaluation of the frozen native predicates have separate records. [Theorem and axiom reconciliation](../../formalization-19835/audit/axiom-reconciliation.json) · [Native evaluation record](../native-runtime-audit/README.md) · [Second evaluation coverage](../second-native-evaluation/README.md)

The archived [Lean driver](ProjectKernel.lean) loads the external imports, collects the project declarations, compares duplicates and calls `Lean.Environment.replay`. The [transcript](kernel.txt) and [audit report](report.json) identify the successful run. The [census program](CountScope.lean) counts the declarations selected by the pinned Lean version using the [same module list](modules.txt). Its output is the [declaration census](scope-counts.json). An earlier integration check separately replayed four endpoint modules. [Earlier endpoint check](../../formalization-19835/audit/entry-report.json)

The driver adapts module loading from LeanChecker, by Kim Morrison and Sebastian Ullrich, and adds a common import boundary and duplicate checks for these project modules. The upstream notice credits copyright to Kim Morrison (2023). [Pinned LeanChecker source](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/LeanChecker.lean) · [Pinned replay procedure](https://github.com/leanprover/lean4/blob/819816b2e0a3bf405af45ae5c7af2491d8f5bee6/src/Lean/Replay.lean) · [Upstream Apache 2.0 license](Lean-LICENSE.txt)

## Checking the records

From the repository root, this command verifies the archived digests against the published source files and final receipt file. It also checks the module lists, external import boundary, transcript digest, and recorded totals. Python 3.9 or later is sufficient.

```sh
python verification/project-kernel-audit/check.py
```

## Repeating the kernel run

Build the frozen sources with the pinned toolchain by following the [Lean build instructions](../../formalization-19835/REPLAY.md). From the repository root, point the driver at the completed output of that build.

```sh
python verification/project-kernel-audit/check.py --replay-dir formalization-19835/replay-output
```

The driver runs the Lean replay and recomputes the census. It checks the Lean version, package revisions and agreement with the archived output. If your package cache is elsewhere, supply its directory with `--packages`. If you have the original integration build objects, use `--objects DIR` in place of `--replay-dir`; the driver then matches all 409 compiled objects against the published receipt hashes before invoking Lean.

**中文摘要**　本记录覆盖两个定理根合计 409 个项目模块。Lean 核对了 18,310 个符合条件的声明，跳过 16 个 `partial` 声明。这里复核的是基于已有公理的推导，902 项原生数值断言仍保留原核验的信任前提。
