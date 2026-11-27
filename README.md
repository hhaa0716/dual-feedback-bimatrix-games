# 从 0.2 到 0.198515——用对偶反馈改进一般双矩阵博弈的近似纳什均衡保证

*From 0.2 to 0.198515 — A Dual-Feedback Algorithm for Approximate Nash Equilibria in General Bimatrix Games*

**English edition** · [Read the paper (PDF)](paper-en.pdf) · [LaTeX source](paper-en/paper.tex) · [Build instructions](REPRODUCING.md#english-edition) · [Main theorem in Lean](optional-native/MainTheorem.lean)

**中文预印本**，2026 年 11 月 28 日。[阅读全文（PDF）](paper.pdf) · [LaTeX 主文件](paper/paper.tex) · [复现指南](REPRODUCING.md) · [Lean 定理入口](formalization/THEOREMS.zh-CN.md) · [来源与归属](SOURCES.md)

**AI 贡献声明**　项目发起人仅提出研究问题。此后，本项目新增的方法设计、证明推导、代码编写、实验与计算复核、Lean 形式化以及论文撰写，几乎全部由 ChatGPT-6.2 Astra 完成。

**AI contribution disclosure.** The human initiator’s contribution was limited to posing the research question. ChatGPT-6.2 Astra carried out nearly all subsequent work on this project, including developing the methods and proofs, writing the code, running experiments and computational checks, formalizing the results in Lean, and writing the manuscript.

对于收益在 $[0,1]$ 内、以有理数显式给出的一般双矩阵博弈，Cogentic 的确定性多项式时间算法保证最大单方遗憾至多为 $1/5=0.2$。本文利用对偶反馈把这一最坏情形上界降至 $39703/200000=0.198515$，绝对降低 $0.001485$。我们还构造了一族博弈，说明把目标精度进一步调低时，本文算法的每一轮退出检验都可能失败。

希望先核对形式化命题的读者，可以直接查看求解器返回的概率以及任意单方混合偏离的收益差。[Lean 主定理原文](optional-native/MainTheorem.lean)

## 两项主要结果

1. **全输入保证。** 对任意尺寸的显式有理双矩阵博弈，算法在输入编码长度的确定性多项式位时间内，返回最大单方遗憾至多为 $39703/200000=0.198515$ 的有理混合策略对。算法在首次规划返回的对偶行策略上重新优化混合列策略。若检验仍失败，所有列便受到同一个对偶权重的约束。再将当前最佳列代入过去各轮的规划，可把预热后失败轮次的对偶斜率上界降低 $3/20$。
2. **指定算法的失败构造。** 对每个有理精度 $4/21\le s<(2-\sqrt{2})/3$，在文中任一组时间参数下，都有有限有理博弈使三项退出检查在规定的整个时域内失败。各轮最佳列和行反馈均唯一。对固定长时域，在文中参数区间内能够保证对所有输入退出的精度下确界落在 $[(2-\sqrt{2})/3,\ 0.198515]$ 内。下端约束本文指定的更新与退出规则。

第 2 节有一个可手算的 $3\times 2$ 例子。同一行反馈与两个纯列分别配对时都失败，与均匀混合列配对时却给出精确均衡。第 3–4 节证明全输入保证，第 5 节解释如何用同一张收益表迫使每轮失败。附录 C 和 D 分别给出主定理的全域证书和反例收益表，附录 J 检验单轮后处理在已发表算例上的效果。

## 复算入口

在仓库根目录执行以下命令。快速复核使用 Python 3.10 或更高版本的标准库。两种语言的论文都使用 XeLaTeX 和 TikZ，中文排版还需要 ctex 和 Fandol。

```sh
python verify.py
python scripts/build.py
python scripts/build.py --lang en
```

单独重放 $0.198515$ 的两套全域证书，还需要支持 C++17 的 GCC。完整复核、实验依赖和输出含义见[复现指南](REPRODUCING.md)。

## Abstract

For arbitrary explicit bimatrix games with rational payoffs in $[0,1]$, we give a deterministic polynomial-time algorithm that returns a rational mixed-strategy profile with maximum unilateral regret at most $0.198515$. The algorithm optimizes a mixed column strategy against the row feedback returned by a first linear program. If the additional test fails, one dual weight constrains the payoff pairs of all columns. Earlier programs also constrain the current best-response column. Combining these inequalities with the recent payoffs retained by the faster filters yields a uniform improvement in the dual slope bound after an initial period. Two interval computations certify the final bound. In the other direction, for each rational $4/21\le s<(2-\sqrt{2})/3$, we construct finite rational games on which every exit test of this algorithm fails throughout its prescribed horizon, with a unique best-response column and row feedback in each round.

## 形式化验证与独立审读

对两张非空的有理收益矩阵，Lean 已把定理 1 的遗憾保证证明到算法的实际返回值。精确规划和有理近似规划各有一个全输入定理，两者使用同一个三变量全域界。该界的原生证书分 17 组重算了 131 个子树，共 96,236 个叶盒。除三个标准公理外，这条证明链使用 131 条依赖 Lean 编译器执行的 `native_decide` 断言。独立的纯内核逐叶重放已提供源码和部分进度。[两个全输入定理](formalization/THEOREMS.zh-CN.md) · [数值与信任范围](formalization/NUMERICS.zh-CN.md)

论文的确定性多项式位时间结论使用经典有理线性规划复杂度界。指定算法的反例族另由第 5 节和附录 D 证明。[复现命令](REPRODUCING.md) · [独立审读记录](reviews/independent-review.md)

附录 K 给出一个只用整数算术与有理上下界的可执行版本。它处理同一类输入，并在原收益上达到同一精度。精确 LP 的调用记录，以及整数版本在指定费用模型下的多项式界，可分别复核。[复杂度复核入口](REPRODUCING.md#怎样复核复杂度)
