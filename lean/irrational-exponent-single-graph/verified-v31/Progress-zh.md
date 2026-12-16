# 单个禁止图的无理 Turán 指数  ·  Lean 4 证明及复核说明

**已在 Lean 中证明 44 页英文讨论稿 Theorem 1.1 的存在结论。** 对每个充分大的素数 k ≡ 1 (mod 117)，令

    ξ = √2/(10⁴k),     α = 2 − k/(2k − 117 − ξ)。

α 无理，1 < α < 3/2。存在固定的有限连通二部图 F，它有圈且无四圈，且有 c,C > 0 和 N ≥ 1，使每个整数 n ≥ N 都满足

    c n^α ≤ ex(n,F) ≤ C n^α。

宿主遍历所有 n 点简单图，计算普通无向边数。拷贝是一份顶点单射，要求保边，允许额外边。F、c、C、N 可依赖 k，全部先于 n 选定。主入口为 Audit/IrrationalSharp.lean 中的 Turaudit.Result.theorem_1_1。素数的存在性由 Nat.exists_prime_gt_modEq_one 给出，故也能取到至少一张图。

## 原证明和形式证明的关系

英文原稿未改动。形式证明改变了两处存在性构造。按新模型重新确定一张固定的禁止图，两个方向共用它。不能由此断言原稿预先选取的特定图也已逐项验证。

* **几何构造**　选择 117 个固定的循环不变整系数多项式。允许每个模型选择一个水平向量，同一模型内所有点共用这个向量。由鸽巢原理得到所需的 m^(2k−117) 个点，同时证明不同水平下的射影分离和下降，保证恢复出的域仍能计数。见 Separation.choose、Level.abundant、Projective.rigidity 及 Projective.goal。这条路线绕开原稿固定代数簇上的 Lang–Weil 输入。
* **全阶数下界**　原稿用增长模数和短区间，Dirichlet 或固定模数素数定理本身不够。这里用 Pell 子列 j=32ℓ，取 s=10⁴ k tⱼ，其中 (3+2√2)^j=dⱼ+tⱼ√2。Aux.automatic_degree 产生 r>0 且 rℓ³ ≤ φ(10⁴k)s，使每个与 s 互素的素数 p 满足 p^r ≡ 1 (mod s)。令 q=p^r，w=s(2k−117)−dⱼ。普通定量素数定理给出 log(n/4)−1 < w log q ≤ log(n/4)，Pell 误差只造成有界的对数损失。有限域模型使用绝对扩张次数 sr。详细参数见 Sharp-zh.md。
* **分析输入**　从 Alex Kontorovich、Terence Tao 和合作者的 Prime Number Theorem and More 原样保留 14 个模块。PrimeTransfer.lean 从其中已证明的 StrongPNT 和 mathlib 的 ψ−θ 界推得 Aux.ordinary。上游定理在同一份核验证书中。没有假设增长模数的素数定理、未证的数值界或额外公理。固定模数的弱版 limit_explicit 独立于 StrongPNT。
* **单图转换**　有限局部检验是证明工具。一个方向从模型中的一份拷贝读出被排除的检验，见 Catalog.rejected。反向若局部检验失败，则经 ForestFill.host 和 Plant.host 实现整张图所需的共同单射。选择器、私有路径、相异性、双向坐标恢复均进入主证明。见报告第 20–29 页。
* **大共度及临界配对**　从 Mass.eventually_law 追到 CycleGroup.impossible、Cubic.moment、Pairing.critical_prune 和 Small.impossible。统一二阶矩和临界删去的见证在证明中实际用到。随后 Mass.Law.draw 和 Mass.Law.upper_two 走阈值 2 的版本。重共度总量足够小，未宣称子图无四圈。Glue.clean 只完成最后的清理。另证的 Mass.cleaning 没有作为主定理的前提。见报告第 30–41 页及 ProofPaths.md。

检查中没有找到推翻 Theorem 1.1 的反例。SmallField.counterexample 在 81 元域中说明删去评价点数条件会出错。原稿保留了该条件。讨论原稿每一步还须区分上面两处改变和等价重写。

## 六个可直接核对的命题

先读仅依赖 mathlib 的 Reference.lean 及 ReferenceNotation.lean。表中名称均在 Turaudit.Result 下。

| 参考命题 | 已证定理 | 内容 |
| --- | --- | --- |
| GoalMain | theorem_1_1 | 对每个充分大的合格素数取图，全阶数双边界 |
| GoalOne | one_graph | 不预给任何参数，存在单张图及无理指数 |
| GoalHosts | ordinary_hosts | 每个充分大阶数都有实际避图见证，任意越过上界的宿主都含有保边单射 |
| GoalLimit | limit_explicit | 独立弱路线给出逐个 δ>0 的全阶数下界、幂次上界和对数极限 |
| GoalFamily | arbitrarily_close | 任给 b<3/2 及素数下限，在更大的素数处实现 b<α<3/2 |
| GoalRatios | same_graph_limits | 同一张 F 同时有严格双边界、对数极限和所有不同幂归一化后的极限 |

最后一条中，b>α 时 ex(n,F)/n^b 趋于零，b<α 时趋于正无穷。这覆盖所有有理 b。b=α 时没有证明正首项极限，也不据此回答预设首项存在的 Erdős 713(ii)。这里没有对所有实数指数的实现作出断言。

## 复核结果

在新目录使用官方 Lean 4.36.0，重新取得并检查全部十项依赖及 mathlib 缓存。重新编译 897 个 Audit 子模块和随附的 14 个素数定理上游模块。9,693 个构建任务完成。逐一检查 5,536 项具名声明，其中 3,524 条 theorem。另有 Consequences.lean 的三条定理。主定理本身涉及 880 个项目模块、5,255 项清单内声明，计入自动生成项共有 8,583 个项目常量。

* 独立命题的参考文件排除了项目模块。首次比较遇到重载数字的证明在定义值中被提取成具名辅助项，在定理类型中仍内联。现改用六个恒等函数的定义域保存命题，CheckPresentation.lean 用 rfl 逐个证明与最初命题相等。比较程序严格匹配以六个定理类型构造的恒等函数的类型和正文，证明文件未变。Lake.Check.compareAt 从类型常量及三公理核对传递依赖，两张可替换项清单皆为空。Lake.Check.checkAxioms 与逐声明检查仅见 propext、Classical.choice、Quot.sound 及其子集。把参考文件当证明输入的反向测试按预期因缺少定理而失败。
* Nanoda 在仅允许上述三公理的配置下检查了 93,067 条声明。Lean 自身的 leanchecker 从空环境重新检查了同一份完整证明导出。证明流的 SHA-256 适用于未压缩字节。未压缩证明流包含 14,411,934 个表达式节点和 89,819 条声明记录。将归纳类型块按类型、构造子、递归器拆开正得 93,067 个常量。不同检查器计数约定有差异。

      参考  12dde90b1348335bfaf6e151ee0afaf2a7f3eb246b8544a6ad37fa4ee6e57d72
      证明  a1f7bc33c7a8e254eb1885418d21833e3852e5ff4198909346e44fff56104f77

源码包为 Irrational-Turan-Lean4-Verified-v31-source.zip，解压后见 README.md。运行 bash reproduce.sh、bash ratios.sh、bash inspect.sh，随后按说明独立构建参考和证明再比较。若只打算重放导出，使用 Irrational-Turan-Lean4-Certificate-v31.zip，在已装好同版 Lean 的 Linux 上运行 bash verify.sh，无须下载 mathlib。

本次形式化重建与报告由 AI 完成，软件复核的范围为给定命题和证明项。本说明没有声称已完成人工同行审查。
