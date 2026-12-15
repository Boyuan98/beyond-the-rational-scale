# 单禁图的系数振荡审计与 Lean 4 证明

**快照 F · 2026-12-14 · 固定图最低目标与原稿 Theorem 1.2 全部结论的 Lean 4 证明**

本次只用 Kang–Wang–Zhao 的 *Bipartite Turán numbers without asymptotic leading coefficients*。核读了上传的 18 页 PDF 与 1341 行 TeX，两者均为版本 0。没有用其他指数振荡稿替换本稿。文献 [12] 只用于检查原稿明确引用的稳定性接口。

|底稿|Library 标识|
|---|---|
|coefficient-oscillation-single-graph.pdf，421743 字节|libfile_fde3_f-213ba008c2fc8191a40def119f19e520_b330f75cfc688191ac1713f5e265a20c|
|coefficient-oscillation-single-graph.tex，62630 字节|libfile_fde3_f-e522d8e1d5d48191804d273290651dec_b330f75cfc688191ac1713f5e265a20c|

## 1　结论的边界

**本版新增。** KWZ.direct_uniform 将统一实数间隙改进为 \(1/(16\cdot10^{55})\)。KWZ.uniform_ternary 保留了近峰图的特征 3 标号和准确对偶。§7.1 详述经编译的子列等价式、四步简化、部分运算恢复与 Erdős 713 (i) 的声明边界。

**公开声明 KWZ.theorem_1_2** 按原稿长度 \(\ell\) 写出一个绝对 \(\varepsilon>0\)，对每个偶数 \(\ell\ge58\) 验证以下全部主张。

- \(H_\ell\) 有 \(7\ell+1\) 个顶点、\(12\ell\) 条边，二部且含圈。删去任意至多一个顶点后仍连通，任一非空子图都存在度至多 2 的顶点。
- \(1/\sqrt2\le\liminf e_n/n^{3/2}\le\sqrt3/2-\varepsilon\)，且 \(\limsup e_n/n^{3/2}=\sqrt3/2\)。
- 对每个长度都有起点 \(K\)，每个 \(k\ge K\) 均有 \(e_{3^{2k}}/3^{3k}\le\sqrt3/2-\varepsilon\)。峰值充要条件对所有 \(n_i\to\infty\) 成立。
- 另外，KWZ.slope_limit 给出对数比极限 \(3/2\)。KWZ.no_leading_coefficient 排除任意实 \(\alpha\) 和 \(c>0\) 使 \(e_n/n^\alpha\to c\)，因此直接否定稿中 Conjecture 1.1。

最低主张是存在一个固定含圈二部简单图 \(H\)，其普通 Turán 数 \(e_n=\operatorname{ex}(n,H)\) 为 \(\Theta(n^{3/2})\)，且 \(e_n/n^{3/2}\) 无实极限。我选原稿 §1.1 的 \(H_{58}\)，使用 mathlib 的 SimpleGraph.Free 和 extremalNumber，允许额外边。**已在 Lean 中无条件证明最低主张。** 入口为 KWZ/Threshold.lean 的 KWZ.exists_bipartite_oscillation，结论直接写出实数的 Θ 与不收敛。Fixed.oscillation 点名 \(H_{58}\)，Fixed.natural_oscillation 给出纯自然数交叉乘法。

本包保留了中间约化 Fixed.conditional_fixed 和 conditional_exists。两者都有显式参数 no。独立定理 Fixed.no_obstruction 已由 Fixed.gap_numeric 证明，并实际传给了这两个接口。KWZ/ 下有 141 个 Lean 模块、14663 行源文件。§3、§4 的证明都用具体的图或真实构造的对象，所用的交换群由置换构造。

- KWZ/Regular.lean 至 KWZ/Prepared.lean 从近峰图推出有限测试条件，含双行重编码、碰撞排除和闭合点消歧。
- KWZ/Accuracy.lean 把截断损失折算到平方归一化。KWZ/Threshold.lean 排除偶次幂近峰图，对任意充分大的 \(V=9^k\) 确认下式可取 \(d=2\cdot10^{200}\)。这给出 \(e_V^2/V^3\le 3/4-1/(8\cdot10^{200})\)。数值只用于证明存在间隙。

## 2　最短的外层接口

置 \(P_k=3\cdot9^k,\ V_k=9^k\)。原文 \(N_j=3^{2j-1}\) 对应 \(P_{j-1}\)。规定谷值间隙为

\[
\exists d\in\mathbb N_{>0}\ \exists K\ \forall k\ge K,\qquad
4d\, e_{V_k}^{\,2}+V_k^3\le 3d\,V_k^3.
\]

这只涉及自然数。其否定可逐次选择严格增长的 \(u_i\)，使 \(V=9^{u_i}\) 上 \(3(i+1)V^3<4(i+1)e_V^2+V^3\)。Lean 的 gap_iff_no_obstruction 及 Fixed.gap_iff 用真正的极值图完成等价。这个单侧条件也包括超峰。仅排除极值数恰趋向峰值的子列，还需要先证上包络，或对超峰的自由图删边至目标附近。换成平方并没有消除结构定理。

§1.1、§2 的固定图有 175 个点，116 个三元组各有两个独立见证，共 407 个顶点、696 条边。Graph.lean 以 Bool 表两行，Fin 58 表环点下标，Fin 57 表非闭合标签，额外的 Bool 区分两个闭合标签。每个见证是行、块、见证编号三者的有序组，只接该块的左点、右点和标签。闭合块的两个端点为下标 57 与 0。一个三元组的两个点与两个见证给出四圈。无孤点保证补孤点保持自由。令 \(q=3^{k+1}, N=q^2/3\)。关系 \(Y+B=\overline{ax}\) 在 \(\mathbb F_q\times(\mathbb F_q/\mathbb F_3)\) 上定义，去环后 \(2e=q(N-1)\)。两个不同见证使三个不同点的和为零，证明用乘法差落到核的两个非零元。两行差每步变号，经过 57 个共享输入后迫使 \(f=t\)，不能嵌入 \(H_{58}\)。

故 \(4e_{P}^2\ge3P(P-1)^2\)。两列各自相邻比是 9。峰下界向右填补，谷上界向左填补，最终 \(n^3\le4\cdot9^3 e_n^2\) 及 \(4e_n^2\le3\cdot9^3 n^3\)。下界自 \(n\ge3\) 起成立。两列有固定平方间隙，若实系数收敛，其平方必收敛，矛盾。故针对最低目标无需 Füredi 的单独上界、近峰任意阶数构造或完整 Proposition 1.3。本包另有独立的全长度路线，覆盖原稿 Propositions 1.3–1.4。

## 3　由禁图条件控制共度，已编译

计算全程把点对有序化，\(r_P\) 含对角定义，关联 \(P\sim Q\) 排除两边对角。总二次矩是 \(\sum_P r_P=\sum_v d(v)^2\)。活点对 \(P\) 关联恰 \(r_P(r_P-1)\) 个有序 \(Q\)。定义 \(W=\sum_{P:r_P\ge4}r_P\) 只取活点对，\(I\) 计 \(r_P=3,\ r_Q\ge4,\ P\sim Q\) 的有序关联。与原稿无序版本分别相差 2 和 4 倍。只控 \(W\) 不能直接把 \(\binom{r_Q}{2}\) 换成 \(O(r_Q)\)。

|原稿|固定 58 的做法和实际依赖|
|---|---|
|Lemma 3.3，式 (5)(6)|Trace、Moments、Schur、Mark、Combined。Frobenius 平方和非负给 \(2\langle X,Y\rangle\le\|X\|^2+\|Y\|^2\)。对 \(F(j)=\mathrm{tr}(BM^j BM^{2r-j})\) 反射后取最大值。以 \(M^lBM^{r-l}\) 和 \(M^{j-l}BM^{r-j+l}\) 配对，得 \(2F(j)\le F(2l)+F(2j-2l)\)，取 \(l=0,1\)。对缩放矩阵的偶次迹用离散凸性，若维数不超过 \(b^k\) 且有正不动向量，则相邻比不超过 \(b^2\)。不用对角化或 Hölder。|
|Lemma 3.3 至 3.4|Word、Cycle、Network、Diffuse、Darts、Peel、Slots、Shape、Embed。标记矩阵取 \(P_aM+B_a\)，混合碰撞也被上界控制，省去二染色。按有向多重边逐词展开，非零项确为闭步。子集最大化内部权重减两倍目标度数和。最后一步第一行换备用点，第二行保留共享点。|
|Lemma 3.4，式 (7)|Mass、PairCount、PairLocal、Transition。局部上界常数放宽至 8，碰撞损失至多 \(120UM\)。取 \(\delta=4096/T\)，若 \(57600U<n,\ n^2\le b^{58},\ 10^9b^2<T\)，及其余正性和局部条件，则 \(M^2<n^3UT\)。|
|Lemma 3.5|Witness、Rate、Large。随机映射 175 个点至大小 \(r\ge61250\) 的共同邻域，非单射占比至多 \(175^2/r\)。每个单射至少有一个见证所需的三元组不足 407 个共同邻点，否则可贪心完成注入。对 232 个见证取并，\(r^3\) 由 464 倍亏缺三元组数控制。总尾项至多 \(188848\,nD^3/A^4\)。|
|Lemma 3.6、Proposition 3.1 的 (1)(2)|Buckets、Reservoir、Weighted、WeightedCount、Bands。取 \(0\le\mu_P\le\alpha,\ \mu_Pr_P\le1,\ \mu_Pr_P^2\le R\)。合法 \(x\) 的权重和为 \(E\)，只保留 \(E\ge T\alpha\) 的 \((Q,b)\)。转移重 \(\mu_{bx}\mu_{bu}/(REr_Q)\)，扣掉重复点后至少留半。中段取 \(\mu=1/r,\ R=A^2\)，混合项取 \(\mu=1/A,\ R=A\)，各取相应支集。无需分段求和。|
|(3)(4)、Lemma 3.2|Quad、FourCount、Small、Scales、Degrees、Cuts、Trim。四点权重 \(1/(A^2r_Q^2)\)，互异量至少 \(r_Q^4/64\)，六个位置对的例外向混合项收费。在最大度约束下按包含关系极大的生成子图中，所有删边接触饱和集，按饱和集大小分块对诱导子图做强归纳。避免了边染色与抽稀。|

若按来函的候选分档，另取 \(e=1/2000\)、\(T=n^{1/14-4e}\)，则 \(T\) 指数减 \(4/58\) 为 \(47/101500\)，符合碰撞预算。实际代入 Lemmas 3.4–3.6，令 \(D=n^{1/2+e}, A=n^{1/7}, B=n^{3/2}\sqrt{DT}\)。\(nD^3/A^4,\ TnD^2/A,\ BA\) 的指数分别为 \(27/14+3e,27/14-2e,27/14-3e/2\)。这里应将前者的总上界记为 \(W_{>A}\)，仅含 \(r>A\) 的尾项。对 \(4\le r\le A\) 还要另计四元组。\(TW_{>A},BA^{3/2}\) 的指数为 \(2-e,2-3e/2\)，可同时支付混合项与小段，完整 \(W,I=O(n^{2-e})\)。把两种 \(W\) 混用会把四元组的代价漏掉。按来函截最高度的 \(\lfloor n^{1-e/2}\rfloor\) 个点时，原稿分块给 \(O(b_n n^{3/2-e/4})\) 损失。余图最大度受总度除以截点数控制，为 \(O(b_n n^{1/2+e/2})\)。如保留抽稀，还须证明抽稀后边量和最大度能同时满足要求。

对式 (5) 的候选配对简化，先取绝对特征值 \(a,b\)，将转置两项配对后利用 \((a^j-b^j)(a^{m-j}-b^{m-j})\ge0\)。式 (6) 先提出 \(a^2 b^2\)。当维数 \(\le s^k\) 且有特征值 1 时，按 \(1/s\) 分割，低端至多 \(s^2\)，高端至多 \(s^2\operatorname{tr}(M^k)\)。所以 \(2s^2\operatorname{tr}(M^k)\) 的建议正确。已编译的 Frobenius 路线还省去对称对角化。

编译版本另选整指数网格 \(n=z^{2000},z>10^9,D=z^{1001},A=z^{286},T=z^{139},b=z^{69}\)。两档 \(U=D/R\) 为 \(z^{715},z^{429}\)。对应 \(M\) 上界为 \(z^{3427},z^{3284}\)。极大项指数 3859，中段至多 3856，混合与小段至多 3999。Grid.errors 给出 \(W,I\le10^9 z^{3999}\)。令 \(z=y^2\)，Trim.trim 给出的有向边损失至多 \(32C y^{5999}\)，\(n=y^{4000}, C=6+100000^{2000}\)。这些阈值极保守，不能据此宣称已求最佳间隙。

## 4　从真实自由图到群阶矛盾，已编译

原稿 §4.1 的 Lemma 4.1 通过标记边把长度缩到四步，以便间隙与长度无关。固定 58 可以不走该步。原稿 §4.2 的 Lemmas 4.2–4.3 与 Proposition 4.4 中，四步两行是五个独立顶点输入、八次核调用。Wang–Zhao 的六次实验属于不同禁图问题。

本包固定图的第一条证明路线是直接数 58 步，每行给每个有序见证对一个 6 选 1 的槽。先用 \(W,I\) 与近峰二次矩得出绝大多数输入对有六个有效槽。对单行，固定环点再取各边的标签和见证。借三元组的对称性，把同一见证对在新输入对上的槽重新编码，可把成功环行单射至“起点、57 个共享输入、58 个槽”的等大空间，逆向亦然。这样不必假设输出独立。同行两个不同边总有一个可单独暴露的端点，撞一个标签至多六个选项，撞见证须落入其邻域。跨行固定共享词和第一行，用从指定中间顶点分别向前、向后读的编码，避免第二行的条件分布偏差。除允许的共享点和两个闭合点，碰撞总率随 \((1+\Delta)/n\) 消失。若 \(f\ne t\)，其余都好时即得到禁图。重选末槽，至多六重收费，排除闭合点歧义。这里“重选”用对换额外均匀槽和末槽的对合实现。末槽不改变前 57 个共享输入。在六次换入均成功并同值的事件上，右行固定，左行任一见证都可用其秩访问，故输出唯一。

|量|Lean 中的上界，均乘 \(\varepsilon\)|关键声明|
|---|---:|---|
|不合格输入对|400|Near.eligible_bad|
|一行失败|23200|Near.fail|
|一行内碰撞|107648|Near.clash|
|一行失败或碰撞|130848|Near.dirty|
|跨行碰撞，按每个方向|26912|Near.cross_both|
|两行失败或闭合点不等|315520|Near.disagree|
|未覆盖输入对|1893120|Near.holes|
|一行中至少一条边未覆盖|109800960|Near.unsteady|
|确定性置换实验失败|220000000|Near.test|

输入 Near 要求禁图、\(\varepsilon n\ge1,\ \Delta\le\varepsilon n\)，以及 \(W,I,\sum d\le\varepsilon n^2\)、\(\sum d^2\le(3+\varepsilon)n^2\)、\((\sum d)^2\ge(3-\varepsilon)n^3\)。在已覆盖的输入上，Strong.turn 和 Strong.swap 给出三元组的全部交换。未覆盖处按恒等补全对应行，得到精确对合。

原稿式 (9)、Lemmas 4.5–4.8 和式 (10)(11) 的后端使用下列已验证替代。每行补成全置换 \(T_x\)，要求为对合。共享词的中间 55 步乘积记 \(W\)，令 \(P=T_aWT_b\)。实验成功即 \(T_{T_x(Px)}y=Py\)。在绝大多数 \((a,b)\) 上，此乘积在 Hamming 距离下接近某行。取一个好基点 \(e\)，以 \(T_eWT_b\) 的近似行重标第三个参数，近对称性给稠密单射。由 \(T_aT_eT_c\) 近对合推出 \(T_eT_a\) 这批行近交换，进而近结合。

Rows、Group、Tables、Select、Rectangle、Sample 把行的近协变和近交换用于排列的等价类。每次乘积取近代表，利用距离间隙得到真正结合律和交换群，用装箱给群阶上下界。参照 [Wang–Zhao，§§4–5，原文第 6–8 页](https://hexagonmath.org/pdf/2612.00389v1#page=6)，其 Lemmas 4.1、4.2、5.1 给出短词与陪集的自足论证。Gowers–Long 提供背景，当前 Lean 链没有引入该近群定理。仅把实数改为自然数并不能承担群恢复的工作。

**独立复核 [12] 原文。** 第 6 页的 Lemma 4.1 先保留两个方向均通过结合测试的对。行单射确保删除坏输出只损失相应个数，补全后每一处改动的原像大小仍受控。固定长度的逆词可用变量代换完成，比较两个至多长二的词只要找到同时合格的一个输入。这个输入的存在只需两个坏集合之和小于总数，不能对所有词同时取并。以同一输入上的行乘关系推出两词相近或相远，选代表时乘积长度至多四，结合律的两边都贴近同一六字词。代表的合格图像在有序对空间中互斥，给出阶数上界。单个中心化子超过半群阶必等于全群，继而中心也超过半群阶。第 7 页 Lemma 4.2 的三元组对换把坏配对的代价保持在同一数量级，按固定一行得常值 \(h\)。Lemma 5.1 令 \(\tau=\sqrt{\varepsilon}<1/6\)，好点差集内的两次平移后，交集至少 \((1-6\tau)|A|>0\)，足以推出加法封闭。按差计交集给阶数上界，\((1-2\tau)^{-1}-1+2\tau\le5\tau\)。这三个论证未发现实质漏洞。这里核验的是 [12] 的相应段落，本文禁图的共度异常还要另行处理。

**Lean 采用的定量替代。** 未归一化 Hamming 距离记为 \(D\)。设 \(A_x\) 是全排列，\(N=|X|\)，若对称错误 \(\le t^2\)、结合错误 \(\le t^3\) 且 \(192t<N\)，KWZ.Stability.select_rows 给容差 \(u=3t\) 的合格行集。代表取满足两条近协变与近交换条件、每条至多 \(2u\) 个例外且在其余点误差 \(\le2u\) 的置换。若 \(D\le4u\) 则等价。距离间隙将 \(D\le32u\) 也压到同一类。乘积选近代表，类代表乘积误差 \(\le8u\)。Group.space_assoc、space_comm 真正证明群律。设恢复群为 \(K\)，则 \(N\le |K|+u,\ |K|N\le N^2+2u|K|\)。Tables.additive 的坏对至多 \(4uN\)。这些定量结论使用的是代表置换的闭包性质，未把 [12] 的原文作为外部假设。

Coset、Neighborhood 得到邻域规格，Variance、Incidence、Aggregate 处理坏度数、未表示点与坏关联。对好对计入至少三个见证，从总二次矩中扣掉，得到 \(3n^2+\sum_w\mathrm{localErr}_w\le\sum_w d(w)^2+3\,\mathrm{bad}\)。反射点由两个见证锁定。Transport、Finish 和 Order 排出指数 2 或 3 的二择一。用 \(2|K|<|J|^2<4|K|\) 排除 2，用 \(n<|J|^2<9n,\ n=9^k\) 排除 3，无需完整恢复 \(K\) 的奇指数或建立向量空间。v4.24.0 在此处实际使用 Multiplicative 与 IsPGroup.exists_card_eq。

not_prepared 的阈值 \(n\ge2\cdot10^{60}\)，度数与对偶容差以 \(10^{14}\) 交叉乘，行对称与实验容差以 \(8\cdot10^{180}\) 交叉乘。取 \(\varepsilon=10^{-200}\) 即可通过上述全部测试，见 Near.prepared。取 \(100000\le y,\ 10^9 C\le\varepsilon y,\ n=y^{4000}\)。删边前后有向边数平方之差至多 \((\varepsilon/2)n^3\)。所以原图若有 \((2e)^2\ge(3-\varepsilon/2)n^3\)，由 Big.extract 可得禁图子图通过全部测试。偶次幂阶时 not_prepared 给出矛盾。全阶数另有 Big.global_upper 的上包络 \((2e)^2\le (3+2\varepsilon)n^3\)，其中可取任意固定 \(0<\varepsilon\le1\) 并随之增大起点。我没有得到能完全跳过群恢复的特征 3 稳定性证明，也没有验证另一张在相同结论下更简单的单禁图。

## 5　固定图的峰值充要刻画，已编译

**Theorem 1.2 的峰值部分** 对固定 \(H_{58}\) 已由 Fixed.peak_iff、Fixed.upper_limit 证明。对任意 \(n_i\to\infty\)，

\[
e_{n_i}/n_i^{3/2}\to\sqrt3/2
\quad\Longleftrightarrow\quad
\exists (j_i)\subset\mathbb N_{>0},\quad n_i\sim3^{2j_i-1}.
\]

这里 \(\sim\) 直接采用 mathlib 的 Asymptotics.IsEquivalent。还给出 Fixed.even_limit_bound 和 Fixed.lower_limit_bound。充分大的偶次幂阶系数和全序列下极限都不超过 \(\sqrt3/2-1/(16\cdot10^{200})\)。

**必要性。** RecoverOrder 重新使用已构造群的阶数界。若为 3 群，\(|K|=3^a,\ |J|=3^b\)，严格窗口给 \(a+1=2b\)。对任意整数 \(L\ge10^{18}\)，Flex 取 \(D_0=9(2L)^3,\ t=\lfloor n/L\rfloor,\ u=\lfloor n/D_0\rfloor\)。取测试倍率 \(E=(2D_0)^3\)，容差 \(\tau=(10^{21}+220000000 E)^{-1}\)。当 \(n\) 足够大且 \(4e_n^2/n^3>3-\tau/2\)，得到某个 \(P=3\cdot9^j\)，满足 \(9n\le10P\le11n\) 和 \(|n/P-1|\le6/L\)。粗窗口内最多一个奇次幂，因此可以固定同一个选择函数，不随精度重新选取序列。NearOrder 将这一步化为收敛判据。Fixed.rigidity 可对给定 \(\eta>0\) 取 \(L>6/\eta\) 并取 \(\delta=\tau/32\)，对充分大的任意 \(H_{58}\)-自由宿主图都成立。

**充分性。** PeakBound 在 \(n\le P\) 一侧用了已经编译核对的 SimpleGraph.antitoneOn_extremalNumber_div_choose_two，即 \(e_n/\binom n2\ge e_P/\binom P2\)（\(n\ge2\)）。在 \(n\ge P\) 一侧只用补孤点。故

\[
4e_n^2/n^3\ge
\begin{cases}
3(n/P)(1-1/n)^2,&2\le n\le P,\\
3(P/n)(P/n-1/n)^2,&n\ge P.
\end{cases}
\]

趋峰序列可以反复跨过 \(P\)，两条下界各自都趋于 3。用 Fixed.rho_upper 从上夹住，再用系数非负开平方。Fixed.upper_graph 的量词还覆盖任意有限顶点类型上的自由图。这里使用全阶数上包络是为了证明峰值，最低振荡链的最终推理仍只需要两列交叉乘法。

## 6　所有偶长度与统一间隙，已编译

对照 TeX 第 118–137、169–188、220–237 行及 PDF 第 2–3 页，入口 KWZ/AllEven.lean 将论文的长度 \(\ell\) 传给 Family.H 的参数 \(m=\ell-1\)。forbidden_fixed 确认长度 58 与前述见证图相同。Family.card_vertex 和 Family.card_edges 分别给 \(7\ell+1\) 与 \(12\ell\)。上文的固定图证明保留，扩展证明另有以下已核查入口。

|声明|已验证的结论|
|---|---|
|KWZ.all_even_oscillation|每个偶数 \(\ell\ge58\) 的图都二部、含圈，极值数有指定阶且系数不收敛。|
|KWZ.all_even_numeric|同一个整数 \(d=2\cdot10^{200}\) 在每个长度上都给出平方谷值间隙。起点 \(K\) 在长度量词之内。|
|KWZ.all_even_peak|任意趋于无穷的阶数序列达到上系数的充要条件。|
|KWZ.all_even_limits|同一个 \(\varepsilon>0\) 下的上极限等式、下极限上界和每个充分大的偶次幂上界。|
|KWZ.Family.upper_graph 与 KWZ.uniform_rigidity|原稿 Propositions 1.3、1.4。后者的 \(\delta\) 在长度量词之外，\(N\) 可随 \(\ell,\eta\) 变化。|

**如何使间隙与长度无关。** 直接做长行试验的失败系数随长度增长。第二条路线始终只调用八次核。为落实 §4.1（第 789–886 行），把两行四步均合法、无多余碰撞且闭合点不同的每个试验当作一条独立的平行边。边的标签保留这次试验，故可随时取出具体完成。直接界定该事件的质量，省去先构造无向标记边集合再估其大小。真正需要的是 Short.rare，未宣称该定理以原稿的表述给出了全部标记边的计数。

1. Binary、Packet 用二染色保留首步的四个端点标签和五个边标签，余下的顶点用另一色。32 个槽中允许有闲置槽，规定颜色的概率至少 \(2^{-32}\)。闭步引理处理两种标签的混合碰撞。
2. Carrier、Specified、NetMark 证明相应无向对称权的总量下界。固定出发有序对，指定标签成为对端或边标签时，每个方向的总质量至多 \(15D/n^3\)，合计至多 \(30D/n^3\)。这里用固定中间点的单射重编码，避免假设反向试验服从未条件化的分布。
3. 设 \(z^{2000}=n\)，\(k=\ell-2\)。在 LongCycle 中取 \(b=z^{80}\)，\(\delta=2^{40}D/(\varepsilon n)\)。有 \(n^2\le b^k\)。只要 \(k^2\cdot24\cdot2^{40}<\varepsilon z\)，过多坏试验即导出长度 \(k\) 的无碰撞闭步。删除闭步的最后一条边，保留其四步完成。余下路径长 \(\ell-3\)，反向时重新定向。Trail、SpliceSites、Splice 保证路径内部单射，接口以外与其余三步不交。新路径接上后三步后，两个共用接点有正确端点，最后两行闭合标签不同。由 Family.embed_slots 得到普通禁图嵌入，矛盾。此处并未假定 \(H_4\)-自由。
4. FamilyGrid、FamilyTrim 只增大阈值和截断常数。取 \(B_m=10^9(m+1)^2,\ C_m=6+B_m^{2000}\)，\(n=y^{4000}\)，\(z=y^2\)。要求 \(y\ge B_m,\ 10^9C_m\le\varepsilon y,\ k^2\cdot24\cdot2^{40}<\varepsilon y\)。Family.eventually_big 实现最终量词，Family.Big.extract 把三项条件变成 Short.Ready。Short.approach_order 及 Family.rho_near 给出与上文相同的窗口。Family.no_window 用 3 倍分离排除偶次幂，Family.tolerance_floor 验算通用分母。

|四步路线的量|Lean 中的上界，均乘 \(\varepsilon\)|
|---|---:|
|一行调用失败、同一行碰撞|1600、512|
|每一方向跨行碰撞、双行不干净|128、4480|
|两行有失败或闭合点不同|4481|
|不覆盖、单行不稳定、最终试验失败|26886、107544、220000|

**核对三槽候选方案。** 论文按无序见证对用三槽。形式化选有序见证对用六槽，每个有效选择正反各占一槽，两个版本的均匀核一致。下面是对三槽方案的手工常数审计。令 \(d\) 是不足三个有效输出槽的有序输入比例，\(M\) 是无向标记边数。用对称核重新编码成功行时，必须用同一个见证对在新输入上查秩。新旧种子间是成功集合上的双射。闭合调用的输入也有逐点 \(n^{-2}\) 的上界，可先忽略另一行，按四个独立环点求和。双行共八次调用失败率至多 \(8d\)。

单行有 6 对环点、4 条边的三个输出各对两个非端点，共至多 \(30/n\)。再比较 6 对不同的边，每对的标签对标签和标签对见证共五项，各至多 \(1/n\)。两见证对相交时，后暴露的独立端点须在前两个见证的邻域并内，至多 \(2\Delta/n\)。合计每行 \((60+12\Delta)/n\)。跨行固定首行含共享词，对次行四点和四对见证与首行至多十六个值比较。一个方向至多 \(16(4+4\Delta)/n\)，反向再计一次。故 \(1300(1+\Delta)/n\) 足够。合法无撞且 \(f\ne t\) 的首步落在标记边上，每个方向至多 \(1/(9n^3)\)。于是
\[
 B=8d+1300(1+\Delta)/n+2M/(9n^3)
\]
可作总失败上界。把 \(f\) 放最后，前七步成功的受限分布在歧义对上的质量最多 \(3B\)，和均匀分布相差的总质量至多 \(8d\)。令 \(u\) 为未覆盖率、\(v\) 为确定性双行失败率，则 \(u\le d+3B+8d,\ v\le B+8u\)。按共享词取众数，\(\sum p_z^2\le\max p_z\) 给出平均行距离至多 \(v\)，逆序误差至多 \(2v\)。故可选 \(e\) 满足缺行率与反转误差 \(q_e+r_e\le u+2v\)。用 \(T_e T_a\) 补行，四次未定义和一次行交换的总损失不超过 \(4(u+q_e)+r_e\le8u+8v\)。该推导止于近结合。上述具体三槽常数没有用作 Lean 前提，在六槽路线中，后端恢复由 Rows 至 Sample 或 §7.1 的 Direct 单独证明。

## 7　其余结论与实际依赖，已编译

**二连通与二退化。** 入口 KWZ.size_and_structure 对所有 \(\ell\ge4\) 已成立。ConnectRow、Biconnected 在删去任意至多一个顶点后工作。同一块的两个幸存点仍经至少一个见证连通。两行中至少有一行的环点全在，连接了全部幸存的共享点。另一行若有缺失的环点，则所有共享点都在，每个幸存环点都能接入。若该行环点也全在，则选任一幸存的共享点。最后，闭合标签和见证均能接到幸存端点。Degenerate 给闭合标签、闭合见证的级别分别为 0、1，环点 \(i\)、非闭合见证 \(i\)、共享点 \(i\) 的级别分别为 \(2+3i,3+3i,4+3i\)，下标从 0 开始。对任意顶点，级别不低于它的邻点至多两个。因此任意非空子图中级别最低的顶点度至多二。

**下极限的下界。** 原稿这里引用 Füredi 的 \(K_{2,3}\) 结果。FurediGraph、FurediCount、FurediField 单独证明所需方向。取奇素数幂 \(q\)，以 \((x,Y)\) 为顶点，其中 \(x\in\mathbb F_q\)，\(Y\) 是非零平方元。边条件为 \(YB=(x+a)^2\)，去掉自环。图有 \(q(q-1)/2\) 点，给定顶点，由每个 \(s\ne0\) 得到不同的候选邻点 \((s-x,s^2/Y)\)，至多一个被删，故最小度至少 \(q-2\)。若两个不同点 \((x,Y),(z,Z)\) 有三个共同邻点，后者的第一坐标 \(a,b,c\) 互异。将两条 \(Z(x+a)^2=Y(z+a)^2\) 型的等式相减并约掉 \(a-b\)，得 \(Z(2x+a+b)=Y(2z+a+b)\)。将 \(b\) 换为 \(c\) 再相减，先得 \(Z=Y\)，再得 \(x=z\)，矛盾。故不含禁图的一个块。补孤点后，Two.bound 给出
\[
q^2\le2n\quad\Longrightarrow\quad (q-2)^3\le4e_n .
\]

为把常数做到 \(1/\sqrt2\)，还要对每个 \(0<d<1\) 证明所有充分大的实数 \(x\) 都有奇素数幂 \(q\in(dx,x)\)。本包自行证明 Band.odd_powers。以下是这条附加数论链的核对方法。

1. Wave、Pulse、Minorant 选实偶光滑紧支撑函数 \(\phi\)，置 \(f=\phi*\phi\)，有 \(f(0)>0\)，\(\widehat f=|\widehat\phi|^2\)。取充分大的 \(A>0\)，则 \(g=Af+f''\) 有 \(\Re g(0)>0\)，而 \(\widehat g(w)=(A-(2\pi w)^2)|\widehat\phi(w)|^2\) 在 \(|w|\ge R\) 时非正。采用指数 \(-2\pi iwu\) 的变换约定。
2. 记 \(\Lambda_o\) 为限于奇数的 von Mangoldt 函数，\(L(s)=\sum_{n\ge1}\Lambda_o(n)n^{-s}\)。在 \(\Re s>1\) 上，\(L(s)-1/(s-1)\) 延拓到闭半平面连续。这一步调用 mathlib 的 ArithmeticFunction.vonMangoldt.eqOn_LFunctionResidueClassAux 与 continuousOn_LFunctionResidueClassAux，取模 2 剩余类 1。未假定素数定理或另行加载外部数论证明库。
3. 固定 \(b>0\)，对 \(s=1+b(\sigma+2\pi iu)\) 积分 \(L(s)e^{2\pi iyu}g(u)\)，先固定 \(y\) 令 \(\sigma\downarrow0\)，再令 \(y\to\infty\)。Pole、MainTerm 用单边指数的 Fourier 变换把极点项写成
\[
 b^{-1}\int_{t+y>0} e^{-\sigma(t+y)}\widehat g(t)\,dt .
\]
两次支配收敛与反演给极限 \(g(0)/b\)。Boundary 用紧支撑控制余项在边界处的收敛，再用 Riemann–Lebesgue 引理令余项消失。这只要求先后极限。
4. Series、Shell 对每个充分大的 \(y\) 取得某个 \(\sigma>0\)，使该积分实部为正。此时绝对收敛，可展开为
\[
 \sum_{n\ge1}\Lambda_o(n)n^{-1-b\sigma}\widehat g(b\log n-y).
\]
故存在奇素数幂 \(q\) 满足 \(|b\log q-y|<R\)。DensePower 取 \(b=2R/(-\log d),\ y=b\log x-R\) 即得结论。FurediLower 取 \(x=\sqrt{2n},\ 0<r<d<1\)，最终 \(q-2\ge rx\)，故系数最终至少为 \(r^3/\sqrt2\)。令 \(r\uparrow1\)。Two.lower_limit 在实数下极限处还调用 Family.coeff_above 确保有界性，因而用到 §3 的控制。它不依赖群恢复。

**实指数。** Exponent 先用 \(n^{3/2}/54\le e_n\le27n^{3/2}\) 对数夹逼。若对任意实数 \(\alpha\) 有 \(e_n/n^\alpha\to c>0\)，改用 \(c/2,c+1\) 夹逼同一对数比，得到 \(\alpha=3/2\)，再由系数不收敛排除。

**声明级复查。** Dependencies.lean 读取 Lean 环境中本项目声明的类型与正文，用 getUsedConstantsAsSet 记录直接引用。下表统计从各个根可达的本地声明、模块及这些声明直接引用的不同 mathlib 名称数。包含自动生成的辅助声明。最后一栏不对 mathlib 内部再做传递闭包。总图有 2972 个本地声明，见 logs/dependencies.tsv。

|根声明（省略 KWZ.）|本地声明|模块|mathlib 引用|
|---|---:|---:|---:|
|exists_bipartite_oscillation|1494|70|1210|
|Fixed.gap_numeric|1404|68|1029|
|Fixed.peak_iff|1489|75|1226|
|all_even_oscillation|1670|92|1236|
|theorem_1_2|1906|115|1884|
|uniform_rigidity|1594|91|1068|
|Two.lower_limit|945|63|1517|
|no_leading_coefficient|1676|93|1266|
|direct_uniform|1590|93|1095|
|Family.direct_goal|1649|92|1243|
|Thin.gap_iff_no_peak|35|4|429|
|uniform_ternary|1555|88|1038|

例如最低目标有一条实际引用路径为 exists_bipartite_oscillation → Fixed.no_obstruction → Fixed.gap → Fixed.gap_numeric → Extract.even_graph → Stability.not_prepared → Stability.finite_obstruction → Stability.sample_recovery。它还可达 Extract.Near.disagree、Codegree.Grid.errors、Fixed.field_free。未经过 Extract.Big.global_upper、Short.rare、Fixed.peak_iff 或 Two.lower_limit。四步缩短和数论分析分别出现在统一间隙与下极限的证明中。

## 7.1　快照 F 的短证明、部分运算与特征 3 模型

**首先区分两个子列命题。** Thin.realized_iff 从极值图中删边，证明对 \(H\ne\bot\) 有「某个 \(n\) 阶 \(H\)-自由图恰有 \(m\) 条边」等价于 \(m\le e_n\)。令 \(c=\lfloor\sqrt{\lfloor3n^3/4\rfloor}\rfloor\)。当 \(d\ge1,\ n\ge8d\) 时，
\[
 3dn^3<4dc^2+n^3,\qquad4c^2\le3n^3 .
\]
这里仅在构造见证数时使用自然数 Nat.sqrt。若无统一间隙，依次取 \(n_i=9^{u_i}\ge8(i+1)\)，令 \(u_i\) 严增、\(d=i+1\)，把超峰图删边至 \(\min(e_{n_i},c_i)\)。Thin.gap_iff_no_window 据此得到纯整数双侧窗等价式，Thin.gap_iff_no_peak 则证明 Gap 当且仅当没有任何这种阶数上**自由图**的系数趋向 \(\sqrt3/2\)。后一个命题不要求上包络。若仅对**极值数**排除趋峰子列，超峰可能绕过检验。Thin.gap_iff_no_extremal_peak 只加偶次幂上的上包络即可。前三项没有用到 §3、§4，故属接口简化。

**四步后端的实质简化。** 设 \(N=|X|\)，\(T_x\) 是用未覆盖处不动的规则补全的对合。\(P=T_aT_eT_c\)，\(R_x=T_{T_x(Px)}\)，成功条件是 \(R_xy=Py\)。由于 \(R_x^{-1}=R_x\)，未归一化 Hamming 距离满足
\[
 D(P,P^{-1})\le2D(R_x,P).
\]
对 \(x\) 直接求和，再对 \(e,a,c\) 求和。设确定性试验失败数为 \(B'=vN^5\)，则
\[
 N\sum_e\mathrm{commErrors}(T_eT_\cdot)\le2B'.
\]
这步不需选择众数。令未覆盖率为 \(u\)。部分表 \(s\) 取 \(a\circ b=s(e,s(a,b))\)，缺项按失败计。ShiftAssoc.lean 中的 PartialTable.pick_middle 证明可取一个 \(e\)，使结合失败率至多 \(8u+2v\)。若直接用完整置换，设对称错误率为 \(u'\le u\)，则结合失败率只需 \(2u'+2v\)。这一点由 Stability.mean_association 给出。若 \(L\ge193,\ N\ge L,\ 40L^3\max(u',v)\le1\)，Stability.direct_rows 用 \(t=\lfloor N/L\rfloor\) 验证两项容差并接到 select_rows。依赖图中 direct_uniform 经过 Short.rare、PartialTable.total_reverse、mean_association、select_rows，不经 sample_recovery。这去除了长词转三词的中间步骤。真正恢复群律、阶数及局部陪集的证明仍在。

**[12] 的独立有限接口。** 以下均已单独编译，主证明只调用其需要的部分。PartialTable.partial_recovery 要求对称部分运算的每行单射，结合测试要求四次调用均有定义且两结果相同。若缺项数 \(\le t^2\)、失败三元组数 \(\le t^3\)、\(192t<N\)，则有有限交换群 \(K\)，可在丢掉至多 \(3t\) 个输入后单射标号，且
\[
 N\le |K|+3t,\quad |K|N\le N^2+6t|K|,\quad
 \#\{\text{坏加法对}\}\le12tN+t^2 .
\]
坏对包括调用未定义或任一有关标号不在保留域内。PartialScale 的 group_at_scale 用每个缺项至少损失 \(N\) 个三元组消去密度前提。对 \(L\ge1,N>0\)，若结合失败率 \(\le(400L)^{-3}\)，删点比例、相对 \(N\) 的群阶误差和坏加法对比例均至多 \(1/L\)。有三元组对换律 \(s(a,b)=c\Rightarrow s(a,c)=b\) 时，affine_at_scale 对移位运算作同样假设，还给出常量 \(h\) 与几乎处处的 \(\phi(a)+\phi(b)+\phi(c)=h\)。Local.coset_real 则验证了 [12] Lemma 5.1 的实数容差。非空有限集 \(A\) 的 \(h-a-b\notin A\) 比例至多 \(\varepsilon<1/36\) 时，有陪集 \(C\) 满足
\[
 (1-\sqrt\varepsilon)|A|\le|C|\le |A|/(1-2\sqrt\varepsilon),\qquad
 |A\mathbin{\triangle}C|\le5\sqrt\varepsilon |A|.
\]

**保留特征 3 结构。** KWZ.uniform_ternary 对任意 \(L\ge10^{16}\) 取 \(\delta=1/(2\cdot10^7 L^3)\)，先固定精度再量化所有偶数 \(\ell\ge58\)。对充分大的自由图，若 \(4e^2\ge(3-\delta)n^3\)，可删至多 \(n^{3/2}/(40L)\) 条边得到 \(F\)。Stability.TernaryModel 给出有限交换群 \(K\)，每个元素均满足 \(3x=0\)，\(|K|=3\cdot9^j,\ \left|n/|K|-1\right|\le6/L\)。至多 \(3n/L\) 个顶点丢失标号，其余标号单射。除至多 \(75n^2/L\) 个有序对外，存在带标号的 \(z\)，满足 Extract.Strong \(F\,x\,y\,z\) 的准确对偶和 \(\phi(x)+\phi(y)+\phi(z)=0\)。这是对抽取出的三元组系统的稳定性，未声称所有近峰图都与有限域下界图在编辑距离下接近。

**新的数值结论。** 取 \(L=10^{16}\)。Family.direct_numeric 直接在偶次幂上排除群阶窗口，Family.direct_goal 给出另一条无条件振荡证明。KWZ.direct_uniform 对全部允许长度可取 \(d=2\cdot10^{55}\)，实数谷值间隙为 \(1/(16\cdot10^{55})\)。前面列出的 \(10^{200}\) 是保留的旧证明的分母尺度。两条路线都不假设 Füredi 定理。

**逐段查验表。** 下面按所给 TeX 的行号定位。表中「替换」指证明了足以供后续调用的版本。

|原稿位置|证明输入和输出|验收点|
|---|---|---|
|§4.1 Lemma 4.1，789–886|禁图、最大度与闭步界给四步坏事件质量，替换标记边计数|Short.rare，Splice.lean 的 Replace.embeds。固定图的原始长行入口不经过此步。|
|§4.2 Lemma 4.2，893–956|截断后近峰、\(W,I\) 与二次矩给输入合格率|Near.eligible_bad。不能仅由平均共度等于 3 推出对偶。|
|Lemma 4.3，957–1025|核的对称、成功行重编码及跨行碰撞界给末项相同|ShortRead、ShortTrial、ShortHits、ShortJoint。固定任意中间位置可反向解码。|
|Proposition 4.4 和式 (9)，1026–1064|末槽交换、消歧给对称部分三元组|ShortReseed 的 Ready.holes，Strong.unique、Strong.swap、Strong.turn。|
|§4.3 Lemmas 4.5、4.6，1086–1145|确定性双行误差给逆序与近结合|Reverse、ShiftAssoc、Direct。区分部分表结合和补全置换结合。|
|Lemma 4.7 与式 (10)，1146–1168|部分运算近结合给仿射规律|PartialScale.lean 的 affine_at_scale 为独立接口。主路线从补全置换直接进入 select_rows。|
|§4.4 Lemma 4.8，1175 起|局部近封闭给陪集与子群阶|Coset、Neighborhood。实数版 Local.coset_real 可另行核对。|
|1180–1256 的阶数论证与式 (11)|按邻域收费的反射点例外、准确对偶、群中平移给指数二择一|Aggregate、Transport、Finish 的 exponent_dichotomy、Order。只排除偶次幂可用 order_exclusion，全阶数模型再用 RecoverOrder 及 Ternary。|

**与 Erdős 713 (i) 的边界。** 本包没有逐字匹配 Google DeepMind Formal Conjectures 的否定声明。KWZ.no_leading_coefficient 是任意实指数的正极限排除，H₅₈ 的边数为 696。转成该库接口还应沿等价重标为 Fin 407，传递二部性、至少两条边和极值数，将对正系数幂函数的 Asymptotics.IsEquivalent 转成商极限。现有 IsEquivalent 只在峰值阶数判据中使用。该适配列作可选后续，不涉及 (ii)。没有对外提交。

## 8　复跑与验收顺序

Lean 4.24.0，Lake 5.0.0-src+797c613，mathlib v4.24.0 固定提交 f897ebcf72cd16f89ab4577d0c826cd14afaafc7。核验用到的 mathlib 声明包括 SimpleGraph.extremalNumber_le_iff、exists_isExtremal_free、card_edgeFinset_map、sum_degrees_eq_twice_card_edges、Finset.sum_mul_sq_le_sq_mul_sq、Matrix.trace_mul_comm、Matrix.transpose_pow、FiniteField 与商群 API。完整导入在各文件首行。

仅检查最低目标时，可直接执行 lake exe cache get 和 bash verify-minimum.sh。该脚本执行 lake build KWZ.Threshold、lake env lean Minimum.lean 以及仅针对这 70 个模块的内核重放。logs/minimum.log 中的 1791 个本地声明包含 1325 个定理。这里统计入口导入的全部本地声明，上一节的 1494 只计从存在定理实际可达的声明。

完整检查在解压目录执行

~~~bash
lake exe cache get
bash verify.sh
lake env lean MainCheck.lean
lake env lean --run KernelReplay.lean
bash dependencies.sh
python3 dependencies.py KWZ.exists_bipartite_oscillation --path KWZ.Stability.sample_recovery
python3 dependencies.py KWZ.theorem_1_2 --mathlib
python3 dependencies.py KWZ.direct_uniform --path KWZ.Stability.select_rows
~~~

脚本含 lake build 和 lake env lean Verify.lean。本快照用 lake build 完成 3463 项构建任务（含缓存依赖）。共核查 183 条声明的 #print axioms，依赖只在 propext、Classical.choice、Quot.sound 三项之内。扫描排除了占位证明、自定义公理与 native_decide。需同时阅读日志底部的类型，特别是 Fixed.no_obstruction、Fixed.oscillation 及 KWZ.exists_bipartite_oscillation。三者均没有图论接口前提。

另用 Lean.Environment.replay 复核了项目入口和 141 个证明模块的全部 2972 个本地声明，含 2239 个定理。KernelReplay.lean 单独导入外部依赖，检查新环境中没有本项目的声明，并拒绝本地公理、unsafe 和 partial 声明。按模块拓扑序调用内核，保留前一模块的整个已核验环境。这样避免将两个文件中的同名私有辅助定理放进同一模块时发生的名称冲突。输出见 logs/kernel-blocks.log。这项复核使用同一版本 Lean 内核，信任基础仍包括该工具链与固定依赖。

按以下顺序可以分段复核。

1. 查看 Graph、Field、Lower 的自环处理和自由性。核对顶点总数、边总数、四圈、峰值边数。
2. 查看 Trace 至 Trim 的闭步、注入、极大共度和最大度截断。核对 Grid.errors 与 Trim.trim。
3. 单独查看 Sample、Aggregate、Certificate 的群恢复输入和结论。确认 not_prepared 在有限群端没有外部稳定性假设。
4. 查看 Regular 至 Prepared 的重编码与消歧，检查从禁图条件导出所有试验预算。检查 Accuracy 和 Threshold 中实际使用的有限数值与阈值。
5. 检查不收敛的量词是所有实数，所用极值数为 mathlib 的普通极值数。核对最终定理的依赖及构建日志。
6. 查看 AllEven、Theorem12 与 Exponent 的量词。检查 Two.bound 的奇素数幂、Band.odd_powers 的区间以及 Two.lower_limit 的有界性条件。核对不同入口是否用到了这条链。

7. 检查 ThinLimit 的量词是任意自由图还是极值图。沿 DirectGap → TernaryGraph → Direct → Reverse 核对四步试验，再从 select_rows 进入实际的有限群构造。查阅 PartialScale 与 RealCoset 的独立接口。

## 9　复建证据和范围

上版 E 从已封装 ZIP 在空的项目构建目录中重新编译全部 129 个证明模块和总入口，外部依赖沿用固定缓存。logs/clean-E.log、logs/archive-E.log 是 E 的复建与 152 项 SHA-256 核对记录。另对 E 的 129 个证明模块、最低目标脚本、内核重放器和版本配置等共 135 个文件做了逐字节核对，F 中的这些文件完全一致。F 新增十二个证明模块。本版 F 的实际检查见 logs/check.log、logs/main-check.log 和 logs/kernel-blocks.log。八个主声明的 #print axioms 均只列出 propext、Classical.choice 与 Quot.sound。logs/dependencies-check.log 记录十二项依赖查询与包含、排除检查。

本包用替代证明实现原稿 Theorem 1.2 的结论，并给出最低存在定理。禁图到谷值这条证明链已经封口。未逐字形式化每个中间估计，未声称原稿的每个原始常数都已被验证。三槽试验的手工预算、引用论文 [12] 的逐句形式化以及求最佳间隙均不在本包的 Lean 结论内。审阅重点仍是图的编码与原稿对应、普通子图量词、阈值依赖于长度的次序及傅里叶变换的约定。八个主声明可在 logs/main-check.log 直接查看公理输出，全句见 KWZ/Theorem12.lean、KWZ/Threshold.lean、KWZ/DirectGap.lean 等。
