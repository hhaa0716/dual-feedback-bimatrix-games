# 完整整数执行的近似均衡与费用

`Feedback.HostJointTheorem.of_cube` 研究同一次 `HostFullExecution.run`。给定定理中列出的三维立方体不等式，对任意正维矩形、收益位于 [0,1] 的两张显式有理矩阵，该次运行返回两个采用公共分母的整数策略数组。解码得到的策略与有理算法的输出相同，双方的单方遗憾各至多 (39703/200000=0.198515)。同一次运行的整数运算费用由一个固定的一元自然系数多项式控制，自变量是 `GameInputSize.encode` 生成的稠密定宽输入位串的长度。立方体不等式是这个包的显式数值前提。

执行入口接收已解码的有理数数组。计费单位 `ticks` 根据整数操作数的位宽，对实现中记录的比较、加减、乘除等指令收费，涵盖输入的分母转换、端点系数规范化、预言机与反馈、分支修复，以及将最终整数坐标和两个公共分母写入返回结果。向量访问与存储分配、Lean 运行时、计费器自身、输入位流解析及输出重新序列化属于该计量模型之外的工作。

## 复核

保留同级的 `formalization`、`oracle-cost` 和 `resource-audit` 三个目录。在本目录使用 `lean-toolchain` 指定的 Lean 4.33.1 运行

```sh
lake build HostCost
lake env lean -DwarningAsError=true Smoke.lean
lake env lean -DwarningAsError=true CheckAxioms.lean
```

`HostCost.lean` 汇总入口，其中 `HostCost.HostJointTheorem` 提供联合结论。`module-map.json` 列出依赖模块的提供项目、实际导入名及源码 SHA-256。文件分属不同的 Lake 库，定理使用原有的 `Feedback` 名字空间。

`Feedback.HostEndpointOracle.run_correct` 将按整数运算执行的端点求解器与论文中的 `solveAt` 证书对应起来。`run_resources` 和 `Represents.mix_resources` 给出逐格规范化、预言机调用和反馈合成的费用及返回整数的位宽。`Smoke.lean` 在一行一列的零矩阵上实际运行求解器，核对门限等于和低于返回上界时的两次判断。

`Feedback.HostFullExecution.encoded_ticks` 给出完整执行的费用上界。`Feedback.ApproximateCalls.call_bounds` 控制外层调用次数，`Feedback.ApproximateCalls.output_eq` 证明带计数的执行保留原算法输出。
