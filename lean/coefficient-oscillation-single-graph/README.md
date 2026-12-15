# 系数振荡的 Lean 4 证明与审计快照 F

本包验证普通 Turán 数的最低目标以及原稿 Theorem 1.2 的全部结论。后者入口为 KWZ/Theorem12.lean 的 KWZ.theorem_1_2。主入口 KWZ/Threshold.lean 的 KWZ.exists_bipartite_oscillation 没有任何额外理论假设。KWZ.Fixed.oscillation 明确指定见证图，KWZ.Fixed.gap_numeric 还给出一个不追求最优的显式谷值间隙。

新短证明入口见 KWZ/DirectGap.lean。KWZ.direct_uniform 证明了 d = 2 × 10^55 的自然数不等式及统一实数间隙 1/(16 × 10^55)。KWZ.uniform_ternary 保留特征 3 标号。Erdős 713 (i) 的原库声明适配尚未包含，详见 Audit-zh.md §7.1。

## 复跑

仅检查最低目标可在解压后含 lakefile.toml 的目录执行 lake exe cache get 和 bash verify-minimum.sh。该脚本只构建 KWZ.Threshold 所需模块，打印见证图、目标和四项公理检查，并重放这 70 个模块的全部声明。输出见 logs/minimum.log。

完整检查在安装 elan 并可取得 GitHub 依赖的环境中执行

```bash
lake exe cache get
bash verify.sh
lake env lean MainCheck.lean
lake env lean --run KernelReplay.lean
bash dependencies.sh
```

脚本依次执行 lean --version、lake --version、lake build、lake env lean Verify.lean 和源码扫描。Lake 构建可利用已有的 mathlib 缓存。若无预编译缓存，直接执行 bash verify.sh 可以从源文件构建依赖，但耗时更长。为复现本次固定版本，请勿先做 lake update。解压目录不含 .lake、二进制工具链、原稿或外部库源码。

Lean 固定为 v4.24.0。mathlib 的 Git 提交为 f897ebcf72cd16f89ab4577d0c826cd14afaafc7，详见 lake-manifest.json。logs/check.log 是在审计目录执行脚本的实际输出。扫描未命中只能作为辅助手段，请以 #print axioms 与定理签名为准。

## 已验证的路线

* Graph、Field、Lower 给出 407 个顶点的具体图、有限域构造以及全阶数低界。Arithmetic、Asymptotic、Main 负责逻辑约化。
* Trim 依赖 Degrees、Scales、Transition 等模块，从具体禁图条件证明高共度两种损失和最大度截断。
* Certificate 结合 Sample、Aggregate、Order 等模块，包含置换恢复有限交换群、局部陪集和阶数排除。
* Regular 至 Prepared 将近峰图化成度数、对偶、对称性和 57 个共享输入的双行实验条件。Accuracy 把删边损失转为平方归一化误差。
* Threshold 证明无条件谷值间隙和主定理。Main 中的 conditional_fixed 与 conditional_exists 是中间接口，最后的 Fixed.no_obstruction 已经消去其 no 参数。

* RecoverOrder、Flex、NearOrder、PeakBound、Peak、Rigidity 给出固定 H₅₈ 的完整峰值充要条件、上极限与偶次幂实数上界。主声明为 KWZ.Fixed.peak_iff、upper_limit 和 rigidity。

* FamilyGraph、FamilyLower、FamilyGrid、FamilyTrim 处理所有偶长度。Short 系列将试验缩至四步。Packet 至 Rare 完成从大质量坏试验到真实长禁图的嵌入。
* FamilyGap、FamilyPeak、FamilyRigidity 证明统一谷值间隙、峰值判据和刚性。按论文的 ℓ 参数书写的入口见 KWZ/AllEven.lean，包括 KWZ.all_even_oscillation、KWZ.all_even_numeric、KWZ.all_even_peak、KWZ.all_even_limits、KWZ.uniform_rigidity。

* ConnectRow、Biconnected、Degenerate 证明二连通、二退化。FurediGraph 至 FurediLower 结合 Wave 至 DensePower 的数论链，证明下极限至少为 1/√2。Exponent 给出 KWZ.slope_limit 与 KWZ.no_leading_coefficient，对所有实指数排除正首项系数。

* Thin、ThinLimit 证明子列等价式。PartialTable、PartialAffine、PartialScale、RealCoset 给出部分运算和陪集的独立有限接口。Reverse、ShiftAssoc、Direct、Ternary、TernaryGraph、DirectGap 给四步短证明及特征 3 模型。

KernelReplay.lean 单独检查已编译的本地声明。完整入口的结果见 logs/kernel-blocks.log。为避免同名私有声明混放，按导入顺序逐模块重放，保留已检验的内核环境。诊断代码不影响定理内容。

本版 183 条公理检查结果见 logs/check.log。logs/main-check.log 仅保留八个主声明的公理及五项主要签名。logs/clean-E.log、logs/archive-E.log 是前一版 E 的独立解包复建记录。构建环境未向项目注入外部公理，也没有引用外部项目中的图论证明。

依赖图查询使用标准库 Python 3。可直接运行以下命令。

```bash
python3 dependencies.py
python3 dependencies.py KWZ.exists_bipartite_oscillation --modules
python3 dependencies.py KWZ.exists_bipartite_oscillation --path KWZ.Stability.sample_recovery
python3 dependencies.py KWZ.theorem_1_2 --mathlib
python3 dependencies.py KWZ.direct_uniform --path KWZ.Stability.select_rows
```

bash dependencies.sh 会用当前编译后的环境重取依赖图，核验十二项依赖断言并与封装图比较。诊断程序不参与数学证明。审计报告见 Audit-zh.md。可在本目录执行 sha256sum -c SHA256SUMS 核对发包内容。脚本不依赖上传的论文才能运行。
