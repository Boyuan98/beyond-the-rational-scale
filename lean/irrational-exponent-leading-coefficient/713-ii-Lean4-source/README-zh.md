# Erdős #713(ii) 的否定回答

**私人研究讨论稿，2026 年 12 月 20 日。** 这是精确首项命题的 Lean 4 源码、复现脚本与核查记录。未投稿或公开，未声称通过人工同行评审。

## 结论

设 $k$ 为充分大的素数，$k\equiv1\pmod {117}$，令
\[
  \xi=\frac{\sqrt 2}{10^4 k},\qquad
  \alpha=2-\frac{k}{2k-117-\xi},\qquad
  c_\alpha=\frac{(\alpha-1)^{\alpha-1}}{\alpha^\alpha}.
\]
存在一张固定有限连通二部图 $F$，含圈且不含四圈，满足
\[
   4/3<\alpha<3/2,\qquad \alpha\notin\mathbb Q,\qquad
   \lim_{n\to\infty}\frac{\operatorname{ex}(n,F)}{n^\alpha}=c_\alpha>0 .
\]
$F$ 在精度、宿主阶数与宿主的量词之前固定。宿主是任意简单图。副本只须单射保边。有限局部测试、定向二部割和随阶数调整的域都只出现在证明里。

## 四个可单独复核的闭命题

| 定理，名称均以 `Turaudit.Exact.` 开头 | 位置 | 陈述 |
|---|---|---|
| `not_erdos_713_ii` | `Exact/Erdos713.lean` | 对 Formal Conjectures 第 713 题第二问整条全称命题取否定。保留至少两条边、$[1,2)$、$c>0$、等价无穷大及有理数像集等条件。 |
| `one` | `Exact/Main.lean` | 单图存在性、无理指数、正的精确首项与全部自然数阶上的极限。 |
| `all_large` | `Exact/Main.lean` | 给出上述 $k$、$\alpha$、$c_\alpha$ 的公式和量词。 |
| `ordinary` | `Exact/Ordinary.lean` | 展开为保边单射。对任意 $\varepsilon>0$ 与所有充分大 $n$，存在超过 $(c_\alpha-\varepsilon)n^\alpha$ 条边的无副本宿主，每个达到 $(c_\alpha+\varepsilon)n^\alpha$ 条边的宿主都含副本。 |

题面来自 [google-deepmind/formal-conjectures](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/713.lean)，文件 Git blob 为 `58409e507a9fc00d2ff4b2c4a22d8a7e97367bef`。只对题面取否定，未导入该仓库的任何命题。独立参考文件 `Reference.lean` 只导入 mathlib。每个目标 $P$ 都作为恒等映射 $P\to P$ 的定义域，可自行阅读。`Compare.lean` 检查类型、值和陈述常量的传递依赖，定理和定义的替换清单均为空。参考文件不含四个待证定理。

## 复跑

在 Linux 安装官方 Lean 4.36.0、Git、Python 3 和 zstd。首次联网构建可在解压出的工程目录执行下列命令。只需检查源文件时，可以在第一行后停下。`evidence/` 只存档本次记录，重新运行写入 `verification/`。

~~~bash
sha256sum -c SHA256SUMS
bash reproduce.sh
bash reference.sh reference.jsonl.zst
bash independent.sh
bash compare.sh
~~~

`reproduce.sh` 使用固定版本的 Git 清单，检查上游提交与 PNT 模块散列，执行 `lake build Exact` 和 `lake env lean CheckFinal.lean`。已按相同提交准备好 Git 依赖及缓存时可传入 `--cached`。本次运行使用各固定提交的源码归档，在本机把相同依赖映射成路径，另建空项目构建目录作复跑。外部 mathlib 缓存和工具链复用，未将本机的路径清单当作可移植配置。若已有独立证书包，可用其中的 `verify-offline.sh` 跳过联网、依赖获取和源文件重编译，直接检查全部证明项。

`reference.sh` 在只含 Lean 和 mathlib 所需外部模块的搜索路径上另行编译 `Reference.lean`。`independent.sh` 导出四条定理的闭合证明，调用 Rust 检查器 Nanoda 及空环境中的 Lean 默认内核。`compare.sh` 比对两个导出并检查公理白名单。导出文件名默认不能覆盖。运行过一次后可在新的解压目录重复执行。可以把两个参数都设为 `reference.jsonl.zst` 做反向测试。此时 `bash compare.sh reference.jsonl.zst reference.jsonl.zst` 应非零退出，报告缺少 `Turaudit.Exact.not_erdos_713_ii`。

## 证明路线

1. `Exact/Window.lean` 至 `Exact/Lower.lean` 给出全阶数精确下界。`all_logs` 同时控制模型大小的对数误差和指数差乘以对数的误差。采用普通强素数定理与有限域素数幂。`Opt.lean` 给出配比及统一上界优化。
2. `SliceProj`、`SliceGrid`、`Pull` 至 `Rule` 在同一坐标系中加强 v31 的恢复结论。`Pull.choose` 在 $n$ 之前一次性选择共同水平系统、特征阈值、局部相容预算和稀疏常数。
3. `Drawing` 至 `Transfer` 处理两种实际表示。通过两个不同点确定一条直线，只需域嵌入。`CutArms` 至 `View` 在预先指定的一侧抽取线性规模区域。`Exclude`、`Reindex` 和 `Conflict` 排除相反角色的稠密重合。
4. `Mix` 保留关联估计中的常数一。`Peel` 至 `Clearance` 用带顶点费用的剥离，把原宿主中的双向记录送进同一张单图所控制的局部清理。`Arcs`、`Reservoir`、`Patch`、`Capture` 和 `Mutual` 确保可在任何剩余总度数足够大的集合里继续抽取，并给出同角色稠密割的实际矛盾。
5. `Atlas`、`Records` 和 `Total` 只按点侧支付主项。`Cap` 和 `Uncap` 除去所有误差，并回到任意普通宿主。`Main` 中 `limit_of_strong` 把两侧接到完全相同的 `PlaneModel.fixed hk Y b`。`at_parameter` 和 `all_large` 消去中间条件。`one` 再用素数存在性固定一张图。
6. 最初的 `Exact/Checkpoint.lean` 只记录下界与常数倍上界。最终四个根定理的证明均不依赖该检查点。

## 版本和权利说明

- 本包继承所给 `Irrational-Turan-Lean4-Verified-v31-source.zip` 中的 `Audit/` 和 `PrimeNumberTheoremAnd/`。原包 SHA-256 为 `d5b5f8582cf2be1e07b291af7d5a50db95519e3ad0e24b5d4dc549405031d3a5`。打包前逐文件检查。上游版本见 [公开 v31](https://github.com/Boyuan98/beyond-the-rational-scale/tree/main/lean/irrational-exponent-single-graph/verified-v31)。对比和构建脚本沿用其方法并适配本次四个新目标。
- 本次新增 `Exact/` 中的数学模块。形式证明确认强存在命题，沿用 v31 的共同水平向量模型并重新选取检验预算。不主张图与用户 44 页讨论稿预选的图相同，也未向特定旧图自动转移极限。无理指数讨论稿与系数振荡研究的禁止图及命题均分开处理。
- 用户所给 61 页中文复核修订稿 v2 第三篇第 1–8 节已提出精确首项、最佳配比和排除两种角色重叠的思路。另存的 49 页中文数学推导使用固定完全交与算术级数中的素数。本正式证书采用替代模型以及加权剥离，验证相同的结论和常数。未声称逐行验证任何自然语言论文。代码和材料在 ChatGPT 与 Codex 协助下完成。
- 初始题面归 The Formal Conjectures Authors（2026），采用 Apache-2.0 许可，见 `licenses/`。PNT 来源、散列与许可见 `pnt-provenance/`。数学工具链与依赖提交见 `lean-toolchain` 和 `lake-manifest.json`。

## 已执行的独立核查

从新的项目构建目录复跑时，原包的所有 Audit 与 PrimeNumberTheoremAnd 数学源文件和本次 48 个 Exact 文件均与首轮编译所用内容相同。外部依赖用固定提交的本地归档和 mathlib 缓存。项目源重新构建后，23 项类型、公理清单与首次打印结果逐字节一致。重新导出四个根定理，解压后的 JSONL 流 SHA-256 也相同。见 `evidence/rebuild-start.log`、`evidence/rebuild-build.log` 与 `evidence/rebuild-reexport.log`。

- 四根证明流的 SHA-256 为 `1d5f25a10696a001611d59f60aeb2d6c322cf14e76b98b51af6e9037b2a4c10f`。
- 隔离编译所得参考流的 SHA-256 为 `d2bfc7bf986db71e8735b4385e91d7e08e6c5b2727f3c3f820bc513babe3dc6d`。
- 另外一份配套的 `713-ii-Lean4-certificate.zip` 的 SHA-256 为 `21cf083773e4437aca2bba844433d7a41c9e80524656eb57a05d6ea000c16c8c`。

这里的完整证明包含 v31 原工程的有限域恢复、高共度配对、临界情况以及普通强素数定理的证明项。日志中的 87,042 是导出环境中声明的数量，包含定义、归纳类型和所需引理。首次编译、独立内核重放、陈述比对与反向测试各自的实际输出位于 `evidence/`。证明流的检查独立于本次在源目录使用的外部模块缓存。

`evidence/offline-reread.log` 是把独立证书包从文件库回读、核对散列并另行解压后，实际执行 `bash verify-offline.sh` 的结果。最后的 missing theorem 来自预期失败的反向测试。
