# 整数宿主的精度和位费用

从本目录运行 `lake build` 可核查 `Feedback.NativeGame.integer_game_guarantee`。保留源码包的同级目录布局，Lean 工具链和依赖版本见本目录的锁定文件。

定理适用于任意两个维度均为正、收益在 [0,1] 内的显式有理双矩阵博弈。整数程序返回每侧一组整数分子和一个公共分母。解码结果逐项等于有理算法在相同输入上的输出，双方单边遗憾均至多为 39703/200000。对同次执行，定理也界定整数操作数计费总和，多项式的自变量为两张支付表按固定位宽编码后的实际位数。

主机等价证明和位费用上界使用 Lean 标准公理。整个全输入结论还通过 `NativeForest.Full` 引入原生证书的 `native_decide` 断言。编译定理入口时会打印具体公理。

规范发布版已使用相邻的 `host-cost` 和 `optional-native` 实际重编。该定理的传递公理恰为三项标准公理和 131 条分片原生求值断言。[规范编译记录及源码哈希](verification/canonical.json) · [规范公理清单](verification/canonical-axioms.txt)

较早的[预核验记录](preflight-axioms.log)使用相同的全域证书和定理入口，保留用于与规范包复核结果对照。

本版对四个补充工程逐模块进行了独立内核重放，全部 123 个本地模块通过。[最终重放清单](verification/supplementary-kernel.json)
