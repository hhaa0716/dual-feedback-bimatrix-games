# 从 0.2 到 0.19835——用对偶反馈改进一般双矩阵博弈的近似纳什均衡保证

*From 0.2 to 0.19835 — A Dual-Feedback Algorithm for Approximate Nash Equilibria in General Bimatrix Games*

**中文预印本** · [论文 PDF](paper.pdf) · [LaTeX 源码](paper/paper.tex) · [复现指南](REPRODUCING.md) · [来源与归属](SOURCES.md)

**English edition** · [Paper (PDF)](paper-en.pdf) · [LaTeX source](paper-en/paper.tex) · [Build instructions](REPRODUCING.md#english-edition)

对于任意两张显式给出的非空有理收益矩阵，若所有收益均在 $[0,1]$ 内，本文的确定性多项式时间算法返回一对有理混合策略，使任何一方单独改用其他混合策略时，预期收益至多增加 $3967/20000=0.19835$。相对于 Cogentic 的 $1/5$ 保证，最坏情形的加性遗憾上界降低了 $0.00165$。时间界按有理输入的二进制编码长度计算，使用固定的长时域和经典有理线性规划算法。

## 为什么能跨过旧证书的端点

Cogentic 的算法把一次线性规划给出的对偶行策略与各个纯列配对。我们再解一个线性规划，寻找能与同一行策略配对的混合列。如果仍然失败，就有一个共同的对偶权重约束所有列。这一步与历史规划对当前最佳列的约束合用，此前已给出 $0.198515$ 的全输入保证。

此前的数值证书还需控制一个三个坐标都等于 $1/4$ 的点。若要求在整个立方体逐点证明特定判据为负，该点给出约 $0.198361096$ 的障碍。新版利用所有轮次来自同一对收益矩阵这一事实。假设三项检验在长时域的每一轮均失败，固定行玩家的一个安全对手，并把当前最佳列代回较早的失败规划。这样可以证明预热后慢支路的平均斜率始终大于 $0.26639$。将预热期单独计费后，只须在慢支路坐标至少为 $0.265$ 的区域上作区间核验。[轨迹不等式及误差账本](verification/target-19835/occupancy/README.md) · [有限区间证书](REPRODUCING.md#interval-certificates)

第 6 节还给出该算法自身的限制。对每个有理数 $4/21\le s<(2-\sqrt{2})/3$，在本文两组时间参数中的任一组下，都有有限有理博弈使三项退出检验在给定时域的每一轮都失败。每轮选中的最佳列和反馈行均唯一。定理 2 及其附录给出了这个失败博弈族的构造证明。

## Abstract

For every pair of explicitly given rational payoff matrices with nonempty finite action sets and entries in $[0,1]$, our deterministic polynomial-time algorithm returns a rational strategy profile in which neither player can gain more than $3967/20000=0.19835$ by deviating. A second linear program searches for a mixed column strategy to pair with the row strategy returned by the first dual program. If this search also fails, one dual weight constrains all columns. Suppose that at $s=0.19835$ all three tests fail in every round of the long schedule. Testing earlier failed programs against a later best-response column then forces the mean slope of the slow filters above $0.26639$ after warm-up. A certificate on the remaining region rules out such a run at $0.19835$. Conversely, for each rational $4/21\le s<(2-\sqrt{2})/3$, we construct a finite rational game on which all three exit tests of this algorithm fail throughout its prescribed horizon.

## 目标精度下的 LP 次数 · LP calls at the target accuracy

在一个三阶有理博弈上，几何分支接收同一反馈直至退出。若每轮重新求解两个规划，取四个分支、步长 $1/2$、公比 $64$ 时，无舍入运行共需 18,081 次 LP。固定首次规划的列策略，在当前行策略到对偶反馈的线段上检验实际遗憾，仅用 3 次 LP 就能解决该例。固定面板的 597 个输入加入该检验后全部在至多 3 次 LP 内达标。另一个 $9\times8$ 有理博弈则使单分支半步调度一直循环，即使每轮都加上线段检验。[复算材料](short-horizon/README.md)

At the target $0.19835$, a three-action game makes the original tests wait exponentially many rounds in the number of geometric filter branches. A line-segment certificate assembled from one primal–dual pair solves this game in three LP calls including initialization. With this check, the 597-game panel terminated within three LP calls on every input. An explicit $9\times8$ game makes one half-step filter cycle even with the extra check. A practical all-input LP-call bound remains open. See the [short-horizon proofs and experiments](short-horizon/README.md).

**跨轮反馈。** 对上述九行八列博弈，前三轮主 LP 的行反馈与列策略任意独立混合仍未达标，四轮即可得到精确证书，计入初始化共需九次 LP。另一个十一行十列博弈使同样的历史组合在整个八相位轨道上失效。求解器有三条可分别运行的修复路径：同轮使用参考对偶反馈需四次 LP，允许引入新的纯列需五次，只混合相邻两轮的参考列策略与主行反馈需六次。[求解命令与分数证书](short-horizon/README.md#two-uses-of-the-reference-lp)

**Cross-round feedback.** On the nine-row example a four-round mixture succeeds after nine LP calls. On an eleven-row example mixtures of primary outputs fail over the entire orbit. Three independent options certify this example in four, five or six calls by using the reference dual, allowing a new pure column, or combining consecutive reference columns with primary feedbacks, respectively. A practical LP limit valid on every input remains open. [Methods and scope](short-horizon/README.md#two-uses-of-the-reference-lp)

## 复现与形式化范围 · Reproduction and formalization

```sh
python scripts/check_manifest.py
python verify.py
python scripts/build.py
python scripts/build.py --lang en
```

**$0.19835$**。解析证明使用显式有理输入、精确线性规划和长时域。慢支路界接到三变量判据后，分别用向外舍入的 binary64 区间和定点整数区间覆盖连续区域。冻结运行分别有 367,062 和 629,560 个叶盒。快速命令核对有理数账本和存档，全覆盖可重新编译运行。[复现指南](REPRODUCING.md#interval-certificates)

**端到端 Lean 验证。** `Feedback.New35.all_games` 证明定理 1 的输出保证。对上述每个输入，使用经典选择固定精确 LP 最优解的 `paperOutput` 返回一对有理策略。任一方改用任意实混合策略的收益增量至多为 $0.19835$。该证明依赖三项标准逻辑公理及 902 项原生数值断言。正文另行通过选取最优基本解和经典有理 LP 算法证明多项式位时间。前版对有理近似 LP 实现的形式化保证为 $0.198515$。附录 J 的四个算例采用实验阈值 $0.198530$。[新版 Lean 定理](formalization-19835/src/New35/AllGames.lean) · [签名及传递公理](formalization-19835/audit/theorems.txt) · [前版算法与定理](formalization/THEOREMS.zh-CN.md)

**End-to-end Lean verification.** The theorem `Feedback.New35.all_games` proves the output guarantee of Theorem 1 for the fixed exact-LP selector. Its proof uses three standard logical axioms and 902 native numerical assertions. The paper proves the polynomial bit-time bound by selecting basic optima and applying standard rational LP algorithms. Theorem 2, the finite-horizon failure construction, has a separate proof in the paper. The earlier approximate-LP implementation has a formal guarantee of $0.198515$. [Proof sources and replay instructions](formalization-19835/REPLAY.md)

**AI 贡献声明**　项目发起人仅提出研究问题。此后，本项目新增的方法设计、证明推导、代码编写、实验与计算复核、Lean 形式化以及论文撰写，几乎全部由 ChatGPT-6.2 Astra 完成。

**AI contribution disclosure.** The human initiator’s contribution was limited to posing the research question. ChatGPT-6.2 Astra carried out nearly all subsequent work on this project, including developing the methods and proofs, writing the code, running experiments and computational checks, formalizing the results in Lean, and writing the manuscript.
