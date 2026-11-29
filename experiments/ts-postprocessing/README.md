# 附录 J 的双矩阵博弈后处理实验

在 Fearnley、Igwe 和 Savani 公布的四个 5×5 博弈中，先固定 TS001 返回的策略，再比较增加参考线性规划前后的最大单方遗憾。这一轮后处理采用实验阈值 **0.198530**。正文定理 1 的全输入保证 **0.19835** 使用精确有理 LP 和完整的多尺度算法。有限精度 LP 实现的全输入保证为 **0.198515**。[论文附录 J](../../paper/edition-a/postprocess.tex) · [四组矩阵及来源](source_fis/provenance.json)

| 实例 | TS001 | 只尝试第一次规划及其反馈的纯列 | 再允许参考规划 | 参考规划增量时间（ms） |
| --- | ---: | ---: | ---: | ---: |
| A | 0.338514 | 0.135605 | 0.135605 | 0（未调用） |
| B | 0.318913 | 0.318913 | 0.115460 | 1.48 |
| C | 0.325432 | 0.325432 | 0.156401 | 1.54 |
| D | 0.325344 | 0.325344 | 0.156401 | 1.60 |

B、C、D 在同一对偶行策略上用普通线性规划最小化最大遗憾，也能得到表中精度。若直接按公开矩阵的原始次序固定第一行，仅用普通规划优化列策略，A 至 D 的遗憾依次为 0.151822、0.115460、0.104392、0.104392，四例也都达标。表中的配对比较衡量在指定 TS 输出上多做一次规划带来的变化。C 和 D 的行收益表仅有一个条目不同。[逐项数值与计时](四例逐项对照.csv) · [策略](results/fis_ts001/strategies.json) · [精确遗憾证书](results/fis_ts001/rational_certificates.json)

## 用标准库核对论文数据

在本目录运行以下命令。

```sh
python audit_paired.py
```

该程序读取原始整数矩阵，对每个玩家独立做精确的最小–最大归一化，然后用分数核对四个输出策略的遗憾。它还核对固定第一行时普通规划的最优性证书、额外 32 个起点和 480 个预定分布样本的计数，以及第 2 节可手算的混合行例子。

## 重新求线性规划

计算环境为 Python 3.12、NumPy 2.5.5、SciPy 1.18.1。用 [uv](https://docs.astral.sh/uv/) 运行以下命令。已有对应 Python 环境时也可直接运行这些脚本。

```sh
uv run --python 3.12 --with numpy==2.5.5 --with scipy==1.18.1 python replay_saved.py
uv run --python 3.12 --with numpy==2.5.5 --with scipy==1.18.1 python sanity.py
```

`replay_saved.py` 从已保存的四组 TS 策略出发，重新执行首个规划、逐纯列检验及需要时的参考规划，将结果与归档数值比较。它也比较直接在原始 TS 行策略上做参考规划的结果。`sanity.py` 在相同的对偶行策略上重新求普通的最小最大遗憾规划，并由保存的最终策略重新生成分数证书。

基线以 glibc 种子 1 初始化，TS001 停止参数为 0.001。归档的基线时间取预热后 7 次运行的中位数，后处理各阶段取 15 次测量的中位数，包含建模、求解和遗憾重算。[原始运行环境](results/fis_ts001/environment.json) · [从固定提交重建 TS001](baseline/README.md)

## 原生初始化与额外起点

```sh
uv run --python 3.12 --with numpy==2.5.5 --with scipy==1.18.1 python first_round_public.py
uv run --python 3.12 --with numpy==2.5.5 --with scipy==1.18.1 python original_control/control.py
```

第一个命令从安全锚点启动，四例均在首个规划通过。第二个命令以种子 198530 生成 80 个正对照扰动，然后对三种尺寸、两种分布各取 80 个样本。后 **480** 例中有 473 例在参考规划之前达标，7 例调用参考规划，其中 4 例在本轮达标。[生成规则](original_control/protocol.md) · [逐例记录](original_control/instances.csv)

四个博弈各增加七个随机起点及一个均匀起点，32 次额外 TS001 运行全部自行达标。计入四个主起点时，归档表共有 36 行。[原始策略](results/fis_starts/strategies.json) · [逐次结果](results/fis_starts/paired.csv)

归档数据保存在 `results/` 和 `original_control/`。重算文件写入 `recomputed/`。
