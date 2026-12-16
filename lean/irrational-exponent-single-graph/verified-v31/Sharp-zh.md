# 单个禁止图的无理 Turán 指数 | 第 30 次复跑

**结论**　已用 Lean 4 证明 44 页英文讨论稿 Theorem 1.1 所述的存在命题。关键入口是 Audit/IrrationalSharp.lean 中的 Turaudit.Result.theorem_1_1。另见只重述命题的 SharpCheck.lean 及其输出 verification/sharp.log。Result.paper、Result.sharp、Result.one_graph 给出逐个充分大的合格 k、选取一个合格 k 和只要求存在一张图的三种表述。

对每个充分大的素数 k≡1 (mod 117)，固定

    ξ = √2/(10⁴k),     α = 2 − k/(2k − 117 − ξ)。

有 1<α<3/2，且 α 无理。存在有限连通、无四圈、含圈的二部图 F 及 c,C>0 和 N≥1，使得每个整数 n≥N 都有

    c n^α ≤ ex(n,F) ≤ C n^α。

这里的极值数是 mathlib 的 SimpleGraph.extremalNumber。取 Fin n 上所有不含 F 的简单图，按无向边数求最大值。包含的定义为有单射图同态。禁止图、常数和阶数阈值在 n 之前选定。命题不涉及首项极限、精确系数或其他指数的实现问题。

## 与原证明的关系

Lean 重建保留目标与核心图论方法，并修改了两个存在性构造。第一，允许各模型选择一个共同的水平向量，同一模型内所有点都须满足这份共同水平。用鸽巢原理代替固定簇上数点，同时证明不同水平之间的射影分离。第二，允许合适的素数幂作为较小的基域阶数，以便用普通定量素数定理覆盖所有 n。**先选定扩大后的模型类，再一次确定禁止图。** 此结论不认证原稿指定的某一个簇或某一张已选图，也没有逐行机验原始的 Lang–Weil、Siegel–Walfisz 路线。没有修改稿件。

第 29 版已经对同一张图证明上界及任意固定指数损失的全阶数下界。其最后一个条件合取项也已经给出从 Aux.OrdinaryPNT 到精确幂次下界的推导。以下记录如何填上该条件，以及为什么无须让模数与 n 一同进入解析数论估计。

## 从公开的 ψ 定理到 θ

经保留许可与出处的上游模块 PrimeNumberTheoremAnd.StrongPNT，定理 StrongPNT 给出正数 b 和隐含常数 C，使得充分大 x 上

    |ψ(x)−x| ≤ C x exp(−b√log x)。

mathlib 的 Chebyshev.isBigO_psi_sub_theta_sqrt 给出 |ψ−θ|≤D√x。取 x=exp L。只要 √L≥2b，就有 exp(L/2)≤exp(L−b√L)。又因 C+D≤exp((b/2)√L) 最终成立，故

    |θ(exp L)−exp L| ≤ exp L · exp(−(b/2)√L)。

PrimeTransfer.lean 的 Aux.ordinary 完成这段推导。θ 与 thetaAP 1 1 的等式是模 1 的恒等式。没有使用 FKS28 所陈述的数值界，也没有假设模数增长时的素数定理。StrongPNT 及最终结论都只依赖 propext、Classical.choice、Quot.sound。

## 为何普通定量素数定理足够

记 (3+2√2)^j=dⱼ+tⱼ√2，D₀=10⁴k，s=D₀tⱼ，w=s(2k−117)−dⱼ。取 j=32ℓ，ℓ≥1。这里的两个自由度要分开。s 控制 Pell 误差，r 是较小基域相对于素域的次数。

* PellSplit 与 Extension 证明存在 r>0，使 rℓ³≤φ(D₀)s，且每个与 s 互素的 p 都有 p^r≡1 (mod s)。对偶数 m，模 dₘ 可取 2 的平方根 2 d_{m/2}，并由显式阶的计算得到 2m 整除 φ(dₘ)。从 t_{4ℓ} 开始，依次用 t_{2m}=2tₘdₘ 三次倍增，每次合并同余时省去一个 ℓ 因子。合入 D₀ 时使用几何级数的整除，引理 overlap 不假设 D₀ 与 tⱼ 互素。
* 令 X=log n−log 4。取最大的可用 ℓ 使 s²≤X，得到 X≤6⁶⁴s²。设 B=rw、L=X/B。对仅依赖固定 k 和特征门槛的 A>0，有 1≤B≤exp(Aℓ) 及 L≥ℓ³/A。于是 √L 的增长足以控制 log B。两端 θ 误差均不超过各自主项的 1/(4B)，故有素数 p 满足 L−1/B<log p≤L。见 Aux.windows、Aux.choose_power。该素数还大于所需的特征门槛，特别是 p>s。
* 取 q=p^r，便有 q≡1 (mod s) 且 X−1<w log q≤X。LabBuilder.laboratory_power 确实用大小为 q 的有限域及其 s 次扩张。分离码使用对素域的绝对次数 sr，特征门槛也对 sr 重新检查。没有把素数情形的检查机械替换为素数幂。
* 令 αⱼ=2−k/(2k−117−dⱼ/s)。模型阶数至多 4q^w≤n。Pell 误差与上述两端界在 Aux.close_loss 中给出

      α log n − αⱼ log(q^w) ≤ 6⁶⁴/ξ + α log 4 + 3/2。

  右边与 n 无关。补孤立点不引入 F。于是原正的边数常数乘以右端常量的负指数，仍是统一的正常数。这里没有让一个依赖 δ 的常数取极限。

## 上界和单图依赖

* §11–14 由实际共度、路径、配对、统一二阶矩和临界删除证明 Mass.eventually_law，再经 Mass.Law.draw、Mass.Law.upper_two 和 Wire.after_two 作用于实际宿主。Glue.clean 单独只完成给定数据后的清理。Mass.cleaning 是另一个已编译接口，终证不调用它。临界配对本身见 PairPrune、NoPairs、CycleFinish。
* §§7–10 的有限局部检验由 Catalog 与 Route 等模块写入单一禁止图，两方向分别通过模型排除和实际宿主的单射嵌入。Certificate.read 恢复共同坐标。后续只对同一张 F 作估计。
* §§3–6 的新几何条件及局部见证见 Projective.goal。共同水平下的点数、全部模型的排除、恢复域的上界计数在 Level.result 和 Level.lower 中使用同一张 PlaneModel.fixed hk (Level.same f c) b。
* Result.theorem_1_1 取满足 Mass.eventually_law 的统一起点，再对每个合格 k 应用 Result.all，用 Aux.ordinary 解除下界前提，取两边起效阶数的共同上界。选取至少一张图另用 Nat.exists_prime_gt_modEq_one。

## 复核入口

本项目 894 个模块，5,530 个显式声明，其中 3,519 条 theorem。另收录 14 个逐字匹配的 PNT 上游模块，不计入这些数字。见 pnt-provenance/ 中的许可、引用、固定提交和哈希。复跑方法见 README.md，源码清单见 declarations.json，逐声明签名与公理检查见 Signatures.md 及 verification/。较早的分阶段说明按当时状态保留。数学结论的最终状态以 SharpCheck.lean 和当前日志为准。

## 证明项与外部重放

主定理的实际引用在 880 个项目模块中触及 5,255 个清单内声明。它与 one_graph 共同导出的证明闭包包含上游依赖。Nanoda 在严格三公理配置下检查 93,025 个声明，未报错。Lean 默认内核又从空环境重放同一份导出并通过。未压缩导出的 SHA-256 为 3033491c381db1c096a5bfce64d134a960e5867b25ea4ac4bad77d6459998788。详见 verification/independent.log、verification/kernel.log、verification/cross.log。检查器验证的是命题所对应的证明项，不代替对原稿文字和模型选择的人工审阅。
