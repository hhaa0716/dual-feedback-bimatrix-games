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

Both editions use the same proofs and computational certificates. Run `python verify.py` for the quick checks, or inspect the statement of the all-input guarantee directly. [Lean theorem](optional-native/MainTheorem.lean)

## 中文版排版

```sh
python scripts/build.py
```

需要 Python 3.10+ 和可在终端调用的 XeLaTeX。TeX 发行版须提供 `ctexart`、Fandol 中文字体、TikZ 和正文引用的常规 LaTeX 宏包。构建脚本重复排版直至引用稳定，并在仓库根目录生成 `paper.pdf`。不同 TeX 版本和 PDF 元数据可导致文件字节不同。本版从发布 ZIP 解压后独立排版，三次 XeLaTeX 后交叉引用稳定；重建 PDF 与随包 PDF 共 42 页，按页提取的全文一致。

## 核对主定理

| 论文中的问题 | 程序 | 可核对的内容 |
| --- | --- | --- |
| 第 3 节和附录 C.1，历史反馈怎样限制当前斜率 | [check_burn.py](verification/cross-round/check_burn.py) | 两组时间参数下的折线积分、预热项与 $3/20$ 截断 |
| 定理 1，整个三变量区域是否满足终止性证明所需的严格上界 | [replay_cross.py](verification/trajectory/proof_cross/replay_cross.py) | 重算有限时域误差，以整数定点区间与向外舍入的 binary64 区间各覆盖一次全域 |
| 删去跨轮约束后同一份证书是否成立 | [check_cap_witness.py](verification/trajectory/proof_cross/check_cap_witness.py) | 固定参数和有理见证点，比较三个斜率上端下判据的符号 |
| 定理 2，指定收益表能否产生预定反馈 | [check_unique.py](verification/cross-round/check_unique.py) 和 [check_translation.py](verification/cross-round/check_translation.py) | 在缩小的有理时间参数上复算最优性、逐列检验和失败轨迹 |

```sh
python verify.py
python verification/trajectory/proof_cross/replay_cross.py
python verify.py --full
```

第一条执行 12 项快速检查。中间一条只重放最终上界。最后一条执行 43 项完整检查，包括推导中使用的较早证书和对照。用 `python verify.py --list` 或 `python verify.py --full --list` 可查看各自清单。

快速检查使用 Python 标准库。完整检查还调用 `g++`，需要支持 C++17、`__int128` 与 SSE2 的 GCC 工具链。使用通常的 Python 模式运行，让脚本中的断言生效。本次发布使用 64 位 Windows、Python 3.12.14、MinGW-w64 GCC 8.1.0 和 TeX Live 2026。

在论文给定的参数下，最终证书的整数实现得到 96,236 个叶盒，binary64 实现得到 78,793 个叶盒，两者都给出全域上界 $-10^{-6}$。包含预热预留项的误差上界小于 $5.473\times 10^{-8}$。从任意输入到三变量判据的归约见正文和核心 Lean 工程。定理 2 在原定时域上的结论来自对轮数的归纳证明，可以与有限实例的逐轮复算对读。[解析归约](formalization/Feedback/PhysicalConclusion.lean)

## 复核附录 J

附录 J 在四个公开的 $5\times5$ 博弈上，从保存的 TS001 输出出发比较两种后处理。实验目标为 $0.198530$。用标准库即可核对主表及最终策略的有理数证书。

```sh
python experiments/ts-postprocessing/audit_paired.py
```

重求线性规划所需的 Python 科学计算依赖、重新生成 TS 基线的方法，以及额外起点和 480 个预定小型博弈的记录见[实验说明](experiments/ts-postprocessing/README.md)。主定理的完整滤波时域极大。实验测量的是给定起点的一轮后处理，耗时会随软硬件环境变化。

## 从游戏输入到输出的 Lean 证明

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

## 独立的纯内核逐叶重放

在已构建核心工程的基础上，从仓库根目录执行以下命令。打包时可核验的已完成分片见冻结进度。完整重放由 2,903 个分片组成，可能长时间运行。[打包时的进度](kernel-replay/progress-at-packaging.json) · [纯内核工程说明](kernel-replay/README.md)

```sh
cd kernel-replay
python -B prepare.py
lake exe cache get
python -B build_serial.py
lake env lean KernelForest.lean
```

生成器校验原始切分记录和展开后各源码的 SHA-256。可用 `python -B build_serial.py --start I --stop J` 复核编号 $I$ 至 $J-1$ 的分片，其中 $0\le I<J\le2903$。分段完成全树后需另行执行 `lake build` 装配总定理。`KernelForest.lean` 打印纯内核路线的全域界和精确算法总定理的公理清单。

## 怎样复核复杂度

| 想复核的问题 | 代码与重建说明 |
| --- | --- |
| 精确算法给普通有理 LP 值求解器发送了哪些二进制问题，接到哪些回复，调用多少次？ | [精确 LP 规约](resource-audit/README.md)记录两种角色顺序的实际调用、消息及输出编码长度。标准有理线性规划定理给出确定性多项式位时间。 |
| 可执行算法怎样计算一对上下界，整数的位宽和计算费用怎样随规模增长？ | [整数零和子程序](oracle-cost/README.zh-CN.md)包含同一次运行的输出证书、费用和一个可直接运行的小算例。 |
| 从显式有理收益表到最终策略，整个可执行算法的整数算术费用是否仍为多项式？ | [完整求解器的计费](host-cost/README.zh-CN.md)按操作数位宽计算整数原语费用。输入表已解码，输出使用整数向量和公共分母。 |

要核对同一次整数运行的正确性和费用上界，可构建最后的合并入口。它通过全域证书消去费用工程中保留的数值前提。[联合定理及复核方法](host-native-joint/README.zh-CN.md)

发布前，四个复杂度工程的 123 个模块另经独立内核逐项重放。各工程自身的早期记录保留了当时的编译状态。本版合并核验覆盖 HostCost 52 项、OracleCost 18 项、ResourceAudit 52 项和联合入口 1 项，四次检查的退出码均为零。[最终重放清单与日志哈希](host-native-joint/verification/supplementary-kernel.json)
