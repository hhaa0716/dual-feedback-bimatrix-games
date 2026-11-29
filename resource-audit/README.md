# 前版 0.198515 的精确有理线性规划归约

本工程核对精度 $0.198515$ 下的精确 LP 调用、编码长度与输出。现稿 $0.19835$ 的精确 LP 输出正确性见单独的 Lean 定理。[现稿全输入定理](../formalization-19835/src/New35/AllGames.lean)

对任意非空的有理矩形双矩阵博弈，若每项收益都在 $[0,1]$ 内，且论文给出的长时钟立方体不等式成立，精确 LP 算法返回一对有理混合策略，双方各自的最大单方遗憾都至多为 $39703/200000=0.198515$。总定理使用两个显式前提。数学前提 `PhysicalConclusion.UniversalBound` 要求整个立方体上的目标函数至多为 $-10^{-6}$。计算前提 `ScalarBinaryClient.Exact` 要求普通有理 LP 的求解器对已取得的最小值返回其规范二进制有理数编码。这两个前提分别出现在 Lean 定理的参数中。[总定理](ResourceAudit/ExactWireTheorem.lean)

给定每个分支对应的有限覆盖树及其检查等式，还可直接调用同一资源结论的证书版本。核心工程的 `CubeCover.Computed.all_checked` 将这些等式推出全域立方体界。两个入口接受外部给出的数学证据，资源项目本身的导入闭包不包含 native 证书数据。[覆盖树接口](ResourceAudit/ForestResource.lean)

## 一次运行的可核验结论

- 对原始两张矩阵编码后，`WireGameAccount.run` 读取输入，返回两种调用计数及策略串。对这同一对策略，Lean 同时证明有理近似均衡条件、原收益表上的两个实数遗憾界以及输出串的长度界。[输入编解码](ResourceAudit/GameInputSize.lean) · [计数与返回](ResourceAudit/WireGameAccount.lean) · [输出编解码](ResourceAudit/ProfileReplyWire.lean)
- 非空 $m\times n$ 游戏在整个运行中至多求解 $2+2T$ 个配对鞍点问题。每个 $r\times n$ 配对问题用 $r+n+1$ 次普通精确 LP 值查询恢复行混合、列混合及共同的值。两个初始安全问题与两种可能的玩家方向合计至多 $2(m+n+1)+2T(2(m+n)+1)$ 次标量 LP 调用。$T$ 是论文长时钟的固定迭代数。[单次 LP 的实际回复缓存](ResourceAudit/ScalarTranscript.lean) · [整次调用计数](ResourceAudit/ScalarCallAccount.lean)
- 每次标量查询只用已经读回的坐标值。当前配对问题按固定次序逐个最小化坐标，前缀等式把此前读回的答案固定下来。最后的向量是原配对问题的极点，因而一套共同分母界同时约束两条策略、值和全部中间答案。零矩阵允许任意有理混合策略作最优解，说明实际返回值的位长需要明确的选解约定。[极点位长](ResourceAudit/BasicSaddle.lean) · [确定性选解](ResourceAudit/BasicLexSaddle.lean) · [精确最优值回调](ResourceAudit/ScalarLPClient.lean)
- 令 $L$ 等于两张原始矩阵的二进制输入串长加 18。多项式由 $Q_0(L)=c+2L+4$、$Q_{j+1}(L)=(16(Q_j(L)+1))^4$ 定义，其中 $c$ 只依赖固定时钟。令 $W=Q_8(L)$、$D=4L+1$、$H=16L+6$。每次实际查询的完整请求至多占 $1+(H+1)+(D+1)+(W+1)+(HD+H+D)(2(W+1)+1)$ 位，规范回复至多占 $3(W+1)+1$ 位。全部输出策略的编码至多占 $(m+n)(3(Q_9(L)+1)+1)$ 位。两个方向的结论都沿用第一项 LP 实际产生的对偶解，舍入在整数上进行。[多项式](ResourceAudit/OraclePolynomial.lean) · [实际前缀串流](ResourceAudit/ActualWireTraffic.lean) · [实际网格位界](ResourceAudit/ExactGridBudget.lean)

固定时钟时，主机只处理多项式长度的整数与有理数。各轮以有限次矩阵扫描、内积、比较和余数排序完成初始化、门限检验、网格更新和退出修复，有理运算次数关于输入维数为多项式。和上述调用及读写界合在一起，这给出到普通有理 LP 精确最优值的确定性多项式时间图灵归约。论文的位时间结论还调用标准的有理线性规划多项式位时间定理。此工程的 Lean 定理覆盖上述运行结果、LP 调用和编码资源；一个具体 LP 实现的图灵机成本需要相应实现及其成本语义。

## 本地复核

将本目录与同一发布版的 `formalization` 保持相邻。`lakefile.toml` 通过相对路径依赖该核心，50 个算法与编码模块及 1 个证书接口模块使用 `ResourceAudit` 模块前缀，Lean 声明沿用 `Feedback` 命名空间。依赖锁和工具链随包提供。进入本目录后运行以下命令。

```sh
python verify_sources.py
lake build
lake env lean -DwarningAsError=true CheckAxioms.lean
lake env lean -DwarningAsError=true Smoke.lean
lake env leanchecker -v ResourceAudit
```

`Smoke.lean` 对单矩阵 $[1/3]$ 验证三次实际二进制请求和规范回复，结果是 `(3, [1, 1, 1 / 3])`。该例中的回调只处理指定实例。总定理对每个满足精确值规范的求解器成立。[测试源码](Smoke.lean) · [来源与 SHA-256](verification/source-sha256.tsv)

最初的资源审计在 Lean 4.33.1 上逐模块以警告即错误重新编译了全部 52 个库模块及 2 个审计文件。两个总定理均只依赖 `propext`、`Classical.choice`、`Quot.sound`，15 项公理查询的并集也只有这三项。当时的内核重放只覆盖 `ResourceAudit.LPHeader`。随后，补充工程用 `leanchecker -v ResourceAudit` 重放全部 52 个本地库模块，每个模块恰好一次，退出码为 0。[初次编译](verification/strict-build.tsv) · [公理输出](verification/axioms.txt) · [实际样例](verification/smoke.txt) · [初次核验状态](verification/verification.json) · [后续重放清单](../host-native-joint/verification/supplementary-kernel.json) · [全库重放日志](../host-native-joint/verification/supplementary-kernel-ResourceAudit.txt)
