# 复现指南

在仓库根目录执行命令。文件之间使用相对路径，下载 GitHub 的源码 ZIP 时请先解压整个目录。[中文 PDF](paper.pdf) · [中文 LaTeX 源码](paper/paper.tex) · [English PDF](paper-en.pdf) · [English LaTeX source](paper-en/paper.tex)

重新排版或重建前，在新解压的目录中核对原始发布文件的 SHA-256。脚本逐文件对照随包清单，可在 Windows、macOS 和 Linux 上运行。

```sh
python scripts/check_manifest.py
```

## English edition

To rebuild the English paper, run the following command from the root of a full checkout or an extracted source archive. It requires Python 3.10 or later and a TeX installation with XeLaTeX, PGF/TikZ, and the packages listed in the preamble. The script runs XeLaTeX until cross-references stabilize and writes `paper-en.pdf` in the repository root. [English preamble and source](paper-en/paper.tex)

```sh
python scripts/build.py --lang en
```

Both editions use the same proofs and computational certificates. Run `python verify.py` for the quick checks, or inspect the completed $0.19835$ exact-LP theorem directly. [Lean theorem at 0.19835](formalization-19835/src/New35/AllGames.lean)

## Short-horizon LP counts

Appendix N studies short schedules at $s=3967/20000$, including a line test and combinations of LP outputs from different rounds. It proves a sharp four-round threshold on one orbit, and exhibits a second orbit where mixtures of all primary outputs fail but keeping both the primal and the dual of the first reference LP supplies a certificate. The exact rational certificates and finite-panel replay are documented in [short-horizon/README.md](short-horizon/README.md). The public Lean theorem continues to cover the original long-horizon output guarantee. The added appendix uses written proofs and separate exact-arithmetic checks.

## 中文版排版

```sh
python scripts/build.py
```

需要 Python 3.10+ 和可在终端调用的 XeLaTeX。TeX 发行版须提供 `ctexart`、Fandol 中文字体、TikZ 和正文引用的常规 LaTeX 宏包。构建脚本重复排版直至引用稳定，并在仓库根目录生成 `paper.pdf`。不同 TeX 版本和 PDF 元数据可导致文件字节不同。

<a id="interval-certificates"></a>

## 复现 $0.19835$ 的慢尺度证书和 $0.19836$ 的缩放证书

在仓库根目录运行以下命令。快速核对使用 Python 3.10+ 的标准库。全覆盖还需要支持 C++17、`__int128` 和 SSE2 的 GCC 编译器。整数和 binary64 程序分别重算各自的闭盒覆盖；两者共用正文的解析归约。

```sh
python -B verification/target-19835/check_frozen.py
python -B verification/target-19835/occupancy/ledger.py
python -B verification/target-19835/occupancy/check_faces.py
python -B verification/target-19835/official35.py
python -B verification/target-19835/cross29_tune/cover.py verification/target-19835/candidate.json --vmin 53/200 --cut .1591 --mode binary
python -B verification/target-19835/cross29_tune/cover.py verification/target-19835/candidate.json --vmin 53/200 --cut .1591 --mode cube --shards 12
```

取 $s=3967/20000$，冻结证书的斜率截断量为 $0.1591$，$\gamma=0.115$，慢坐标的下限为 $53/200$。持续失败时，除去长度占比小于 $2\cdot10^{-52}$ 的预热段，解析证明给出 $v>0.26639$。两套实现对剩余区域分别核对 367,062 和 629,560 个叶盒。整数上界为 $-87965/2^{40}$，统一放宽到 $-8\cdot10^{-8}$ 后，扣除有限时域和预热代价仍有大于 $2.5260\cdot10^{-8}$ 的余量。[占据估计](verification/target-19835/occupancy/README.md) · [binary64 记录](verification/target-19835/completed.log) · [整数分片记录](verification/target-19835/completed-shards.log)

另一路线将列收益按固定常数缩放，在整个三维区域核验证书，给出 $4959/25000=0.19836$。独立复算该路线可执行以下命令。

```sh
python -B verification/target-19836/time_ledger.py
python -B verification/target-19836/replay_frozen.py integer --jobs 4
python -B verification/target-19836/replay_frozen.py binary --jobs 4
```

**English.** The first four commands for $0.19835$ check archived outputs, rational constants, and the finite-horizon error budget. The next two recompile and run the independent binary64 and integer verifiers on the restricted domain. The three commands for $0.19836$ reproduce a different argument on the full cube. The earlier $0.198515$ Lean endpoint appears below.

同一精度另有一次较早的独立试验，取 $v\ge17/64$、截断量 $3/20$ 和 $\gamma=0.114999$。该次 binary64 检查验收了 384,295 个叶盒，整数进程在主核验完成后中止。上面所列 629,560 个整数叶盒属于 $v\ge53/200$ 的正式纸面证书。后文的 Lean 证明使用 $v\ge17/64$，另有自己的整数树及编译记录。[早期运行和正式证书的记录](verification/target-19835/gate-audit.md)

## 复现前版 $0.198515$ 及反例

| 论文中的问题 | 程序 | 可核对的内容 |
| --- | --- | --- |
| 第 3 节和附录 C.1，历史反馈怎样限制当前斜率 | [check_burn.py](verification/cross-round/check_burn.py) | 两组时间参数下的折线积分、预热项与 $3/20$ 截断 |
| $0.198515$ 证明中，整个三变量区域是否满足终止性证明所需的严格上界 | [replay_cross.py](verification/trajectory/proof_cross/replay_cross.py) | 重算有限时域误差，以整数定点区间与向外舍入的 binary64 区间各覆盖一次全域 |
| 删去跨轮约束后同一份证书是否成立 | [check_cap_witness.py](verification/trajectory/proof_cross/check_cap_witness.py) | 固定参数和有理见证点，比较三个斜率上端下判据的符号 |
| 定理 2，指定收益表能否产生预定反馈 | [check_unique.py](verification/cross-round/check_unique.py) 和 [check_translation.py](verification/cross-round/check_translation.py) | 在缩小的有理时间参数上复算最优性、逐列检验和失败轨迹 |

```sh
python verify.py
python verification/trajectory/proof_cross/replay_cross.py
python verify.py --full
```

第一条执行快速检查，中间一条只重放 $0.198515$ 证书。最后一条执行完整检查，包括两套新证书、较早的证书和对照。用 `python verify.py --list` 或 `python verify.py --full --list` 可查看各自清单。

快速检查使用 Python 标准库。完整检查还调用 `g++`，需要支持 C++17、`__int128` 与 SSE2 的 GCC 工具链。使用通常的 Python 模式运行，让脚本中的断言生效。本次发布使用 64 位 Windows、Python 3.12.14、MinGW-w64 GCC 8.1.0 和 TeX Live 2026。

在 $0.198515$ 的参数下，前版证书的整数实现得到 96,236 个叶盒，binary64 实现得到 78,793 个叶盒，两者都给出全域上界 $-10^{-6}$。包含预热预留项的误差上界小于 $5.473\times 10^{-8}$。从任意输入到三变量判据的归约见正文和核心 Lean 工程。定理 2 在原定时域上的结论来自对轮数的归纳证明，可以与有限实例的逐轮复算对读。[解析归约](formalization/Feedback/PhysicalConclusion.lean)

## 复核附录 J

附录 J 在四个公开的 $5\times5$ 博弈上，从保存的 TS001 输出出发比较两种后处理。实验目标为 $0.198530$。用标准库即可核对主表及最终策略的有理数证书。

```sh
python experiments/ts-postprocessing/audit_paired.py
```

重求线性规划所需的 Python 科学计算依赖、重新生成 TS 基线的方法，以及额外起点和 480 个预定小型博弈的记录见[实验说明](experiments/ts-postprocessing/README.md)。主定理的完整滤波时域极大。实验测量的是给定起点的一轮后处理，耗时会随软硬件环境变化。

## 从游戏输入到输出的 Lean 证明（$0.19835$）

`Feedback.New35.all_games` 证明，对任意正维数以及收益在 $[0,1]$ 内的两张有理收益矩阵，长时域精确 LP 算法 `Feedback.PaperAlgorithm.paperOutput` 返回两组有理概率。任一方改用任意实概率混合策略的收益增量至多为 $3967/20000$。[主定理](formalization-19835/src/New35/AllGames.lean) · [收益界和实际输出的定义](formalization-19835/src/New35/PaperStatement.lean)

两个项目根合计覆盖 409 个模块。最初的两阶段核验先固定依赖对象，再在隔离目录中从源码重编最后四个模块，包含全输入定理的入口。LeanChecker 复核了这四个模块。最终逐模块清单给出了所有 409 个对象的来源与哈希，便于把后续核验和这里的证明对应起来。[最终逐模块清单](formalization-19835/audit/receipts.json) · [隔离后的实际重编记录](formalization-19835/audit/entry-report.json) · [逐项公理对账](formalization-19835/audit/axiom-reconciliation.json)

锁定的编译器为 Lean 4.33.1。总定理使用逻辑公理 `propext`、`Classical.choice`、`Quot.sound` 和 902 条原生数值断言。这些断言依赖 Lean 编译器及其运行时，使用原生加速库的构建还依赖相应的 C 工具链。[定理签名及公理原文](formalization-19835/audit/theorems.txt) · [构建与信任范围](formalization-19835/audit/review.json)

在新的源码目录中可重建全部冻结项目模块。Lake 提供锁定的 mathlib 依赖。

```sh
cd formalization-19835
lake exe cache get
python -B replay.py --run replay-output
cd ..
python -B scripts/check_replay_axioms.py formalization-19835/replay-output/theorems.txt
```

本次 Lean 证明采用 $v\ge17/64$ 的受限区域、$0.15$ 的截断量及 $\gamma=0.114999$。前述两套 C++ 证书采用 $v\ge53/200$、$0.1591$ 及 $\gamma=0.115$；它们证明相同精度，使用各自的叶盒划分和误差账本。精确 LP 的确定性多项式位时间见正文的有理线性规划分析。

**English.** The Lean endpoint proves the output guarantee of the long-horizon exact-LP solver at $0.19835$. The paper gives the bit-complexity argument and the separate failure construction of Theorem 2. Both replay modes need the pinned dependencies. Run the final command above on the resulting theorem log to compare the exact axiom names for each declaration. The earlier approximate-LP implementation and its cost model retain their $0.198515$ guarantee. [Ordinary and accelerated replay instructions](formalization-19835/REPLAY.md)

## 从游戏输入到输出的 Lean 证明（$0.198515$）

保留三个相邻目录的相对位置。安装 elan 和 Git，使用各项目锁定的 Lean 4.33.1 与 mathlib。首次构建需取得锁定依赖。`lake exe cache get` 用于取得依赖的构建缓存。要重做原生数值计算，请从新解压的源码树开始。依次执行下列命令。

```sh
cd formalization
lake exe cache get
lake build
lake env lean -DwarningAsError=true CheckAxioms.lean
lake env leanchecker -v Feedback

cd ../optional-native
lake exe cache get
lake build
lake env lean -DwarningAsError=true NativeAxioms.lean
lake env leanchecker -v NativeForest
```

核心工程的归约把唯一的全域数值前提写为真实函数的不等式。原生工程以编译器执行的整数计算逐盒证明该不等式，并将其代入精确、近似两种规划算法的归约。`NativeAxioms.lean` 打印全域界与两个算法定理的签名及传递公理，其中 131 条 `native_decide` 断言对应 131 个子树。原生工程的 `leanchecker` 重放接受这些等式断言。[定理签名与算法](formalization/THEOREMS.zh-CN.md) · [数值证书与信任范围](formalization/NUMERICS.zh-CN.md)

核心工程的冻结报告列出复核的模块与公理，原始日志保留内核实际重放的模块名。[核心核验报告](formalization/verification.json) · [核心内核重放日志](formalization/audit/final-kernel.log)

## 前版 $0.198515$ 的纯内核逐叶重放

这条路线针对前版的全立方体证书。封存时已验收 2,903 个分片中的 585 个，覆盖 96,236 个叶盒中的 19,227 个。在已构建前版核心工程的基础上，从仓库根目录执行以下命令。[打包时的进度](kernel-replay/progress-at-packaging.json) · [纯内核工程说明](kernel-replay/README.md)

```sh
cd kernel-replay
python -B prepare.py
lake exe cache get
python -B build_serial.py
lake env lean KernelForest.lean
```

生成器校验原始切分记录和展开后各源码的 SHA-256。可用 `python -B build_serial.py --start I --stop J` 复核编号 $I$ 至 $J-1$ 的分片，其中 $0\le I<J\le2903$。分段完成全树后需另行执行 `lake build` 装配总定理。`KernelForest.lean` 打印纯内核路线的全域界和精确算法总定理的公理清单。

## 怎样复核复杂度

以下四个历史工程的端点为 $0.198515$。新版精确算法的分析以标准有理线性规划位复杂度为依据。

| 想复核的问题 | 代码与重建说明 |
| --- | --- |
| 精确算法给普通有理 LP 值求解器发送了哪些二进制问题，接到哪些回复，调用多少次？ | [精确 LP 规约](resource-audit/README.md)记录两种角色顺序的实际调用、消息及输出编码长度。标准有理线性规划定理给出确定性多项式位时间。 |
| 可执行算法怎样计算一对上下界，整数的位宽和计算费用怎样随规模增长？ | [整数零和子程序](oracle-cost/README.zh-CN.md)包含同一次运行的输出证书、费用和一个可直接运行的小算例。 |
| 从显式有理收益表到最终策略，整个可执行算法的整数算术费用是否仍为多项式？ | [完整求解器的计费](host-cost/README.zh-CN.md)按操作数位宽计算整数原语费用。输入表已解码，输出使用整数向量和公共分母。 |

要核对同一次整数运行的正确性和费用上界，可构建最后的合并入口。它通过全域证书消去费用工程中保留的数值前提。[联合定理及复核方法](host-native-joint/README.zh-CN.md)

发布前，四个复杂度工程的 123 个模块另经独立内核逐项重放。各工程自身的早期记录保留了当时的编译状态。本版合并核验覆盖 HostCost 52 项、OracleCost 18 项、ResourceAudit 52 项和联合入口 1 项，四次检查的退出码均为零。[最终重放清单与日志哈希](host-native-joint/verification/supplementary-kernel.json)

## Reproducing the native arithmetic audit

The original build checked all 902 numerical obligations. The audit matched each compiled Boolean expression to its frozen inputs and compared the operations and initialized tables across the two build environments. A later direct evaluation stopped after five of its 48 scheduled batches had complete exit receipts. Those receipts cover 94 distinct pieces and 64,527 of the 619,425 initial leaf boxes. [Comparison of the build environments](verification/native-runtime-audit/README.md) · [Second evaluation and receipts](verification/second-native-evaluation/README.md)

The project-wide kernel audit covered both roots and their combined closure of 409 modules. After identifying 26 repeated declaration records, it counted 18,326 distinct declarations. Lean's replay checked 18,310 of these and skipped 16 partial declarations. This pass reused the previously compiled native decisions. [Kernel replay scope and records](verification/project-kernel-audit/README.md)

原始构建完成了 902 项原生数值检查。另行安排的第二遍直接求值已经停止，具有完整退出收据的五批共覆盖 94 项、64,527 个初始叶盒。两个项目根的内核复核也已完成，409 个模块含 18,326 个不同声明，其中 18,310 个经 `Lean.replay` 检查，16 个 `partial` 声明按工具规则跳过。内核复核沿用了既有原生数值断言。仓库根目录的 `python verify.py` 会核对这两份归档记录。重建模块后，可按内核说明重新执行整个项目的内核复核。[第二遍直接复算](verification/second-native-evaluation/README.md) · [项目内核复核](verification/project-kernel-audit/README.md)
