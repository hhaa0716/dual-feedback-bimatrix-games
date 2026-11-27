# 三公理端点的全立方体重放工程

本目录给出可继续运行的长时间计算。生成器已经用固定输入复跑，生成的 2,903 个 Lean 证明模块和最后的装配模块分别通过 SHA-256 校验。此前已完成的严格数值分片列在 `progress-at-packaging.json` 中。全体 96,236 个叶盒的纯内核计算仍在进行，引用其结果前须取得最后装配定理的成功编译与公理输出。

将本目录放在锁定的 `formalization` 目录旁，使用 Python 3.10 或更新版本，以及 `lean-toolchain` 所指定的 Lean 4.33.1。先构建 `formalization` 以提供物理结论和逐盒区间算术的证明，然后在本目录执行

```text
python -B prepare.py
python -B build_serial.py
lake env lean KernelForest.lean
```

第一步从压缩的原始分裂记录生成证明源码，并逐文件对照 `GENERATED-SHA256.txt`。每个叶盒用 `decide +kernel` 对坐标和算术表达式进行现场计算。`Feedback.CubeCover.Computed.accepted` 固定判定阈值为 −1099512/2⁴⁰，忽略记录中附带的旧上端。11,609 个小子树通过两子盒覆盖父盒的定理合成五棵根树。

第二步串行编译，可重复运行并复用 Lake 已构建的分片，也可用 `--start I --stop J` 仅编译编号从 I 到 J−1 的分片。分段完成全部分片后，执行 `lake build` 装配根树和游戏结论。开发机上对 13 个分层样本的计时，按叶类型数量折算约为 64 单核小时，实际耗时取决于机器、内存和并行负载。

最后一步打印实数立方体界 `Feedback.CubeCover.Computed.objective_bound` 和游戏结论 `Feedback.KernelAudit.game_guarantee` 的公理。第三方复跑可将这两个结果与另一个工程的 Lean 原生全域计算、独立 C++ 实数界计算分别核对。
