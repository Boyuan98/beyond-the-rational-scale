# 无理 Turán 指数的 Lean 4 审计 · 第十一次快照

只使用 44 页英文讨论稿 An irrational Turán exponent for a single forbidden graph。未修改原文。本版覆盖第 2 节清理命题的普通图量词、模型蕴涵、第 11 节严格对数上极限。Theorem 1.1 仍未全部形式化。配对和临界证明在内，见 Cleaning-zh.md 及其前序分项记录。

## 可独立核查的结论

**Mass.proposition** 在 Lean 中给出如下结论。对充分大的整数 k，对任一有限连通二部普通图 H，只要求 H 至少有一条边，就存在整数 m 和 Fin m 上一张连通、含圈、无四圈的二部图 F。同时有下面两项性质。

1. 对每个三维向量空间中的关联模型，若其中有 F 的普通非诱导拷贝，就有 H 的普通非诱导拷贝。模型由互异射影点、互异射影线以及在这两组对象之间全部成立的关联构成，见 Core.ForcesInPlanes。不允许擅自删去模型的一些关联后仍调用这一性质。对原文这种全关联模型的子图，排除 F 的正确做法是在全模型排除 H，再沿嵌入下拉。
2. 对一切充分大的 n、任意 T ≥ 2 和任意有限二部宿主 J，若 v(J) ≤ n，E ≥ n^α，e(J) ≥ E/4，Δ(J) ≤ ⌊n^((1+η)/2)⌋，且 J 不含 F，则有普通子图拷贝 G ⊑ J。G 不含 H、仍为二部图，v(G) ≤ n，e(G) ≥ E/16，每个顶点的度至少 E/(8n)，并保留原度上界，且 S_T(G) < (√n)^(4−δ)。这里 E 是实数，原下界与原尺度使用外部的 n。返回值中 G ⊑ J 是 SimpleGraph.Copy 的非空性，包含保边的顶点单射。

k 的门槛不依赖 H，n 的门槛可依赖 k 和 H。将 T=1000m 代入得到 **Mass.paper_threshold**。这一步不要求 k 为素数。指定符合算术条件的 k 时仍用 choose_k。

## 与上一版的差别

- **Mass.log_limsup** 给出原文对数上极限的严格不等式。对 Cubic.Ambient 中的序列取任意最终至少为 2 的阈值 uᵢ，若宿主最终是二部图，则 limsup log_{Nᵢ}(1+S_{uᵢ}) < 4。这里保留 Ambient 的全部规模、度数、阻挡集、着色成本和局部矩常数假设。证明从没有严格幂次节省推出下界子列，再调用 Mass.impossible。固定正间隙可以依赖序列。
- **Core.to_clean_copy** 将两次剥离与去孤立点得到的保边单射作复合并返回。旧签名 to_clean 由它直接推出。**Core.Draw.general** 选取任意有限顶点集到 Fin n 的嵌入补入孤立点。边数不变，入像的度不变，像外的度为零。F 含圈且连通，所以没有孤立点。补点不能产生它的拷贝。清理后的最小度严格为正，故清理图不能用到补点，沿单射拉回原宿主。**Inc.parts** 由二染色构造真正的图同构，包含所有顶点。
- **Mass.Law.draw** 直接使用高共度估计 S₂ 并调用 LossPower.from_mass 的 T=2 实例。对这一份清理图再用 S_T ≤ S₂，即在选择输出图后还可以放大阈值。Mass.proposition 的书面量词将 T 放在 n 之后，证明内部用的是同一个 T=2 见证。因而第 7 节中可以把非重相异点对当作至多有一条公共线处理。对偶线对同理。
- **Wire.choose_two** 先取一个任意大的合法素数 k，再量化有限选择器数据，经 Wire.after_two 对同一 F 合并上下界。现只需在清理后对阈值 2 实现 Plane，省去了向变化阈值推广的工作。这个装配定理依然有实质前提。

## 尚缺的输入

须构造实际选择器与检验族 Family，给出 Supply (fieldModels B)、Counting k R 以及 Plane (numbered (H D t)) k 2 R。特别是清理结论本身不会产生表、标签、域或完整的共同坐标实现。弱目标和严格 Θ 目标都还需要这些数学输入。严格目标另需 UniformWindow 的一致解析估计，固定模数素数分布不能代替。无用户公理仅说明每条带假设声明在其假设下成立。

## 复跑与定位

Lean 4.36.0，mathlib4 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。新目录中共享同一固定上游依赖，重建 408 个模块。逐条列出 2769 个显式名字的签名和公理依赖，其中 1786 条 theorem。仅见 propext、Classical.choice、Quot.sound 的子集。参见 README.md、verification/summary.log 和 Signatures.md。建议按 CleanProp、CleanAll、Parts、CleanDraw、CleanEstimates、CleanWitness、CleanPad、ToClean、MassLimsup、MassCleaning、AfterTwo 阅读。各阶段的说明仅反映当次快照。
