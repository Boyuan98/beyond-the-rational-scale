# Beyond the Rational Scale: Oscillation and Transcendence in Bipartite Turán Numbers
### 《越过有理之阶：二部图 Turán 数的振荡与超越》

[English](#english) · [中文](#中文)

> **Status Notice / 审核与发布声明**
> - **Work 1 (Leading-Coefficient Oscillation)** has been human-verified and posted as preprints: **Single forbidden graph** on [arXiv (2612.24129v1)](https://arxiv.org/abs/2612.24129) / [Hexagon (2612.01416v1)](https://hexagonmath.org/pdf/2612.01416v1), and **Finite forbidden family** on [Hexagon (2612.00389v1)](https://hexagonmath.org/pdf/2612.00389v1). The Lean 4 formalization for the single-graph result is publicly available under [`lean/coefficient-oscillation-single-graph/`](./lean/coefficient-oscillation-single-graph/).
> - **Work 2 (Exponent Oscillation)** is shared strictly as a **discussion draft**. **Human review and Lean 4 formalization are still in progress**, and working Lean files remain **private**.
> - **Work 3 (Irrational Exponents)** is shared as a **discussion draft**. Its **Lean 4 formalization (`v31`) and `v31.1` supplementary audit** are now completed and publicly available under [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/) (manuscript **human review is still in progress**).
> - **Work 4 (Zarankiewicz–Turán Orientation Gap)** is shared strictly as a **discussion draft**. **Human review and Lean 4 formalization are not yet completed** (the manuscript includes AI-assisted construction and proof development via OpenAI Codex and awaits full human verification).
> - **Works 2, 3, and 4 will not be posted to any preprint server while human review is incomplete.**
> - **工作一**（系数振荡）已由人工参与并完成审核，以预印本形式发布：**单图**见 [arXiv（2612.24129v1）](https://arxiv.org/abs/2612.24129) / [Hexagon（2612.01416v1）](https://hexagonmath.org/pdf/2612.01416v1)，**有限图族**见 [Hexagon（2612.00389v1）](https://hexagonmath.org/pdf/2612.00389v1)；单图结果的 Lean 4 形式化已公开于 [`lean/coefficient-oscillation-single-graph/`](./lean/coefficient-oscillation-single-graph/)。
> - **工作二**（指数振荡）目前仅作为**讨论稿**公开，**人工审核与 Lean 4 形式化均尚未完成**，相关 Lean 工作文件**暂不公开**。
> - **工作三**（无理数指数）目前作为**讨论稿**公开，其 **Lean 4 形式化证明（`v31`）与 `v31.1` 补充核查包**已完成并公开于 [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/)（论文正文**人工审核仍在进行中**）。
> - **工作四**（Zarankiewicz 与二部 Turán 数的方向间隔）目前仅作为**讨论稿**公开，**人工审核与 Lean 4 形式化均尚未完成**（该稿件包含由 OpenAI Codex 辅助完成的构造与证明推演，尚待完整人工核验）。
> - **在人工审核完成前，工作二、工作三和工作四不会发表在任何预印本网站上。**

---

<a id="english"></a>

## English

### 1. Origins and Historical Context

In extremal graph theory, the Turán number $\mathrm{ex}(n, F)$ is the maximum number of edges in an $n$-vertex simple graph containing no copy of $F$ as a subgraph. While the Erdős–Stone–Simonovits theorem determines $\mathrm{ex}(n, F)$ asymptotically for every non-bipartite graph $F$, the **degenerate (bipartite) regime** has remained far more elusive.

Since the late 1960s, Erdős and Simonovits investigated whether bipartite Turán numbers must still obey clean power laws. In particular, **Erdős Problem #713** ([erdosproblems.com/713](https://www.erdosproblems.com/713); Erdős–Simonovits 1970, 1982; Erdős 1981, 1988; Füredi–Simonovits 2013) asks two foundational questions for every bipartite graph $F$ containing a cycle:

1. **Asymptotic power-law form**: Must there exist $\alpha \in [1, 2)$ and $c > 0$ such that $\mathrm{ex}(n, F) = (c + o(1)) n^\alpha$, or at least the weaker power-law bound $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ (Simonovits 1984)?
2. **Rationality of the exponent**: Whenever $\mathrm{ex}(n, F) = \Theta(n^\alpha)$, must $\alpha$ be rational?

A closely related dual question—the **Rational Exponents Conjecture**—asks whether every rational $r \in (1, 2)$ occurs as a Turán exponent. That conjecture was resolved affirmatively by Bukh and Conlon (2018) for finite forbidden families and by Conlon, Janzer, Jiang, Kim, Lee, Liu, Longbrake, and Yepremyan (2026) for single forbidden graphs. However, realizing every rational exponent leaves open the converse question posed by Erdős Problem #713: *given* a fixed bipartite graph $F$, can its Turán number fail to have a leading coefficient, fail to have a limiting exponent, or converge to an **irrational** exponent?

A companion conjecture of **Erdős and Simonovits** (Füredi–Simonovits 2013, Conjecture 2.12; Dong–Gao–Liu 2025, Conjecture 1.3) asks whether forbidding only a single fixed orientation of a bipartite graph $F=(A,B)$ inside $K_{n,n}$ can change the order of magnitude of the extremal number: must the Zarankiewicz number $z(n, n, F)$ always satisfy $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$ (equivalently $O_F(\mathrm{ex}(n, F))$)? As shown by Dong, Gao, and Liu (2025), this orientation problem is also equivalent to a conjecture on gluing two copies of $F$ at a single vertex (and extends analogously to edge gluing).

### 2. Overview of Results: Erdős #713 and the Zarankiewicz Orientation Conjecture

Taken together, Works 1–3 address—and refute—**both halves** of Erdős Problem #713, while Work 4 applies the same finite-projective-plane rigidity framework to separate oriented Zarankiewicz numbers from ordinary bipartite Turán numbers by a polynomial factor:

| # | Work | Status | Target Conjecture / Question | Main Result |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Leading-Coefficient Oscillation** | **Human-verified preprints** ([arXiv:2612.24129v1](https://arxiv.org/abs/2612.24129), [Hexagon 2612.01416v1](https://hexagonmath.org/pdf/2612.01416v1), [2612.00389v1](https://hexagonmath.org/pdf/2612.00389v1)) & **Lean 4 formalized** ([code](./lean/coefficient-oscillation-single-graph/)) | Existence of $c > 0$ in $\mathrm{ex}(n, F) \sim c n^\alpha$ (Erdős #713) | Constructs infinitely many 2-connected, 2-degenerate bipartite graphs $H_\ell$ ($\ell \ge 58$ even) with $\mathrm{ex}(n, H_\ell) = \Theta(n^{3/2})$ whose ratio $\mathrm{ex}(n, H_\ell)/n^{3/2}$ has $\limsup = \sqrt{3}/2$ (attained iff $n_i \sim 3^{2j_i-1}$) and strictly smaller $\liminf$. |
| **2** | **Exponent Oscillation** | **Discussion draft** (human review and Lean 4 formalization in progress) | Existence of $\alpha$ in $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ and even $n^{\alpha + o(1)}$ (Erdős #713) | Proposes infinitely many connected $C_4$-free bipartite graphs $F_k$ ($k \equiv 1 \pmod{117}$ large prime) for which $\liminf \frac{\log \mathrm{ex}(n, F_k)}{\log n} \le \beta - \epsilon < \beta = \limsup \frac{\log \mathrm{ex}(n, F_k)}{\log n}$, where $\beta = \frac{3k-234}{2k-117}$. |
| **3** | **Irrational Exponents** | **Discussion draft** (**Lean 4 formalized**: [v31 + v31.1 audit](./lean/irrational-exponent-single-graph/); human review in progress) | Rationality of $\alpha$ when $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ holds (Erdős #713) | Proposes connected $C_4$-free bipartite graphs $F_k$ ($k \equiv 1 \pmod{117}$ large prime) satisfying $\mathrm{ex}(n, F_k) = \Theta(n^\alpha)$ with the irrational exponent $\alpha = 2 - \frac{k}{2k - 117 - \sqrt{2}/(10^4 k)} \notin \mathbb{Q}$. |
| **4** | **Zarankiewicz–Turán Orientation Gap** | **Discussion draft** (human review and Lean 4 formalization not yet completed) | Whether $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$ (Erdős–Simonovits Zarankiewicz / gluing conjecture) | Proposes 2-connected $C_4$-free bipartite graphs $F_k$ (prime $k > 10^{38}$, e.g. $k = 2^{127}-1$) with unequal part sizes such that $z(n, n, F_k) = \Omega_k(n^\alpha)$ and $\mathrm{ex}(n, F_k) = O_k(n^\beta)$ for $\alpha = 2 - \frac{k}{2k-1} > \beta = 2 - \frac{k^2}{2k^2-k-1}$, giving $z(n,n,F_k) \ge n^{\epsilon_{F_k}} \mathrm{ex}(n,n,F_k)$ and an analogous polynomial separation for crossed vertex or edge gluing. |

*Note on verification*: Work 1 already provides a complete, human-verified disproof of the asymptotic leading-coefficient part of Erdős #713 (both for finite families and for single graphs), with the single-graph result posted on arXiv and verified in Lean 4. For Work 3, the Lean 4 formalization and independent audit (`v31` + `v31.1`) of the existence theorem are now complete and public, while manuscript human review is ongoing. Work 2 remains under both human review and Lean 4 formalization, and Work 4 is currently an unverified discussion draft awaiting full human audit and formalization. Once independently human-audited, Works 2 and 3 would establish a **double negation** of Erdős #713, and Work 4 would further disprove the Erdős–Simonovits Zarankiewicz orientation conjecture with a polynomial gap.

### 3. Significance and Technical Progression

A unifying theme across all four works is **algebraic rigidity enforced by a fixed forbidden subgraph**:

- **Work 1 (Additive group rigidity at $n^{3/2}$)**: Near-extremal $H_\ell$-free graphs induce an approximate partial Steiner triple system, from which one recovers an abelian group $K$ of order $(1+o(1))n$ and a subgroup $J$ of order $(1+o(1))\sqrt{3n}$ over $\mathbb{F}_3$. The ratio $|J|^2/|K| \to 3$ forces $n$ close to an odd power of $3$, preventing convergence of $\mathrm{ex}(n, H_\ell)/n^{3/2}$.
- **Work 2 (Field recovery and sparse scale windows)**: Replacing additive groups by incidences in finite projective planes $\mathbb{P}^2(\mathbb{F}_{p^{sk}})$—combined with cyclically invariant complete intersections and a single-graph encoding of bounded algebraic tests—restricts the order of any dense $F_k$-free graph to sparse logarithmic windows, forcing the logarithmic exponent $\log \mathrm{ex}(n, F_k)/\log n$ itself to oscillate.
- **Work 3 (Frobenius eigenlines and Pell approximation)**: Building on the field-recovery and codegree machinery of Work 2, restricting inputs to prescribed Frobenius eigenspaces whose codimension ratios $d/s$ approximate $\xi = \sqrt{2}/(10^4 k)$ via Pell-equation solutions produces a fixed irrational loss in dimension while keeping upper and lower bounds within a constant factor at every sufficiently large order $n$.
- **Work 4 (Asymmetric trace constraints and dual coordinate recovery)**: In $\mathbb{P}^2(\mathbb{F}_{p^k})$, imposing a linear trace condition $\mathrm{Tr}\,\lambda = 0$ on line slopes and a degree-$k^2$ trace condition $\mathrm{Tr}\,f_c(x) = 0$ on point coordinates yields an incidence graph with $p^{2k-1}$ vertices per part and $p^{3k-2}$ edges avoiding $F_k$ in one orientation. When both orientations are forbidden, applying the coordinate-recovery machinery twice—interchanging points and lines between the two applications—forces the same vertices to satisfy both a multilinear equation (from the first recovery) and an incompatible absolutely irreducible degree-$k^2$ equation (from the second), cutting the surviving points to $O_k(q^{2-2/k})$ and yielding a polynomial gap between $z(n,n,F_k)$ and $\mathrm{ex}(n,F_k)$.

Together, these constructions suggest that the asymptotic landscape of bipartite Turán and Zarankiewicz numbers is far richer than the classical rational-exponent and orientation-invariance picture: finite projective geometry and arithmetic over finite fields can be encoded directly into a single forbidden bipartite graph.

---

<a id="中文"></a>

## 中文

### 1. 起源与历史脉络

在极值图论中，Turán 数 $\mathrm{ex}(n, F)$ 表示不含图 $F$ 作为子图的 $n$ 阶简单图所能拥有的最大边数。对于非二部图，Erdős–Stone–Simonovits 定理已完全刻画了其渐近行为；但当 $F$ 为 **二部图**（退化情形）时，问题远为困难。

自 20 世纪 60 年代末起，Erdős 与 Simonovits 持续追问：二部图的 Turán 数是否必然服从规整的幂律渐近？其中最具代表性的 **Erdős Problem #713**（[erdosproblems.com/713](https://www.erdosproblems.com/713)；Erdős–Simonovits 1970, 1982；Erdős 1981, 1988；Füredi–Simonovits 2013）对任意含圈二部图 $F$ 提出了两个核心问题：

1. **渐近幂律的存在性**：是否必然存在 $\alpha \in [1, 2)$ 与常数 $c > 0$，使得 $\mathrm{ex}(n, F) = (c + o(1)) n^\alpha$，或者至少满足更弱的幂律形式 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$（Simonovits 1984）？
2. **指数的有理性**：若 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ 成立，指数 $\alpha$ 是否必为有理数？

与之相对的“逆问题”是著名的 **有理指数猜想**：$(1, 2)$ 中的每个有理数是否都能作为某个二部图的 Turán 指数实现？Bukh 与 Conlon（2018）对有限禁图族给出了肯定回答，Conlon、Janzer、Jiang、Kim、Lee、Liu、Longbrake 与 Yepremyan（2026）进一步对单禁图证明了该猜想。但“所有有理数皆可实现”并不等价于 Erdős #713：对一个**给定的**二部图 $F$，其 Turán 数是否可能不存在首项系数、甚至不存在极限指数，或者在极限指数存在时竟为**无理数**？

此外，**Erdős 与 Simonovits** 还提出了另一项密切相关的猜想（Füredi–Simonovits 2013, Conjecture 2.12；Dong–Gao–Liu 2025, Conjecture 1.3）：对于给定固定二部划分的二部图 $F=(A,B)$，在 $K_{n,n}$ 中**仅禁止 $F$ 的一个方向**得到的 Zarankiewicz 数 $z(n,n,F)$，与**同时禁止两个方向**得到的二部 Turán 数 $\mathrm{ex}(n,n,F)$（等价于普通 Turán 数 $\mathrm{ex}(n,F)$）是否总为同阶，即是否恒有 $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$？Dong、Gao 与 Liu（2025）证明，该猜想等价于两份 $F$ 在单顶点处粘合的极值猜想，并在边粘合情形下有对应版本。

### 2. 成果总览：Erdős #713 的双重否定与 Zarankiewicz 方向猜想

本仓库收录的四份工作一脉相承：工作一至三层层递进，直指 **Erdős #713 的两个核心命题**（构成“双重否定”）；工作四将同一套有限射影平面刚性框架延伸至方向问题，给出 Zarankiewicz 数与二部 Turán 数之间的多项式级间隔：

| 编号 | 工作 | 当前状态 | 针对的核心猜想与问题 | 核心结论 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **系数振荡** | **已完成人工审核与单图 Lean 4 形式化**（单图 [arXiv:2612.24129v1](https://arxiv.org/abs/2612.24129) / [Hexagon 2612.01416v1](https://hexagonmath.org/pdf/2612.01416v1)；有限图族 [Hexagon 2612.00389v1](https://hexagonmath.org/pdf/2612.00389v1)；[Lean 4 代码](./lean/coefficient-oscillation-single-graph/)） | $\mathrm{ex}(n, F) \sim c n^\alpha$ 中首项系数 $c > 0$ 是否存在（Erdős #713） | 构造无穷多个 2-连通、2-退化二部图 $H_\ell$（偶数 $\ell \ge 58$），满足 $\mathrm{ex}(n, H_\ell) = \Theta(n^{3/2})$，且 $\mathrm{ex}(n, H_\ell)/n^{3/2}$ 的上极限为 $\sqrt{3}/2$（沿 $n_i \to \infty$ 达到当且仅当 $n_i \sim 3^{2j_i-1}$），下极限严格更小。 |
| **2** | **指数振荡** | **讨论稿**（人工审核与 Lean 4 形式化尚未完成） | 极限指数 $\alpha$（乃至 $\mathrm{ex}(n, F) = n^{\alpha+o(1)}$）是否存在（Erdős #713） | 提出无穷多个连通无 $C_4$ 二部图 $F_k$（充分大素数 $k \equiv 1 \pmod{117}$），使 $\liminf \frac{\log \mathrm{ex}(n, F_k)}{\log n} \le \beta - \epsilon < \beta = \limsup \frac{\log \mathrm{ex}(n, F_k)}{\log n}$，其中 $\beta = \frac{3k-234}{2k-117}$。 |
| **3** | **无理数指数** | **讨论稿**（**已完成 Lean 4 形式化与 v31.1 补充核查**：[Lean 4 代码与核查包](./lean/irrational-exponent-single-graph/)；论文人工审核尚未完成） | 当 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ 成立时，$\alpha$ 是否必为有理数（Erdős #713） | 提出连通无 $C_4$ 二部图 $F_k$（充分大素数 $k \equiv 1 \pmod{117}$），满足 $\mathrm{ex}(n, F_k) = \Theta(n^\alpha)$，且指数 $\alpha = 2 - \frac{k}{2k - 117 - \sqrt{2}/(10^4 k)}$ 为无理数。 |
| **4** | **Zarankiewicz 方向间隔** | **讨论稿**（人工审核与 Lean 4 形式化均尚未完成） | 是否恒有 $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$（Erdős–Simonovits 方向 / 粘合猜想） | 提出部大小不等的 2-连通无 $C_4$ 二部图 $F_k$（素数 $k > 10^{38}$，如 $k = 2^{127}-1$），满足 $z(n, n, F_k) = \Omega_k(n^\alpha)$ 且 $\mathrm{ex}(n, F_k) = O_k(n^\beta)$，其中 $\alpha = 2 - \frac{k}{2k-1} > \beta = 2 - \frac{k^2}{2k^2-k-1}$，从而有 $z(n,n,F_k) \ge n^{\epsilon_{F_k}}\mathrm{ex}(n,n,F_k)$，并对交叉顶点粘合与交叉边粘合给出同等的多项式级分离。 |

*审核说明*：工作一已经由人工完成全面审核（单图结果已发布于 arXiv 并完成 Lean 4 形式化验证），正式否定了 Erdős #713 的首项系数渐近部分（涵盖有限图族与单图）。工作三的主定理存在性证明已完成 Lean 4 形式化与独立核查（`v31` + `v31.1`），目前正继续推进论文正文的人工审核；工作二仍处于人工审核与 Lean 4 形式化阶段；工作四目前为尚未完成人工审核与形式化的讨论稿。一旦独立人工审核全部完成，工作二与工作三将共同构成对 Erdős #713 的完整**双重否定**，而工作四将进一步以多项式级间隔否定 Erdős–Simonovits 的 Zarankiewicz 方向猜想。

### 3. 学术意义与技术演进

贯穿四份工作的核心主线，是**由单个禁子图强制诱发的代数刚性**：

- **工作一（$n^{3/2}$ 阶的加群刚性）**：近极值不含 $H_\ell$ 的图诱导出近似部分 Steiner 三元系，从而恢复出 $\mathbb{F}_3$ 上阶为 $(1+o(1))n$ 的阿贝尔群 $K$ 及其阶为 $(1+o(1))\sqrt{3n}$ 的子群 $J$。比值 $|J|^2/|K| \to 3$ 迫使 $n$ 接近 $3$ 的奇次幂，阻止 $\mathrm{ex}(n, H_\ell)/n^{3/2}$ 收敛。
- **工作二（有限域恢复与稀疏尺度窗口）**：将加群替换为有限射影平面 $\mathbb{P}^2(\mathbb{F}_{p^{sk}})$ 中的关联结构，结合循环不变完全交与有界代数测试的单图编码，将稠密无 $F_k$ 图的阶数限制在稀疏对数窗口内，迫使对数指数 $\log \mathrm{ex}(n, F_k)/\log n$ 自身发生振荡。
- **工作三（Frobenius 特征线与 Pell 逼近）**：在工作二的域恢复与共度控制框架上，将输入限制在指定的 Frobenius 特征子空间中，并通过 Pell 方程解令余维比 $d/s$ 逼近 $\xi = \sqrt{2}/(10^4 k)$，在所有充分大阶数 $n$ 上保持上下界同阶的同时引入固定的无理维数损失。
- **工作四（非对称迹条件与双次坐标恢复）**：在 $\mathbb{P}^2(\mathbb{F}_{p^k})$ 中对直线斜率施加线性迹条件 $\mathrm{Tr}\,\lambda = 0$、对点坐标施加 $k^2$ 次多项式迹条件 $\mathrm{Tr}\,f_c(x) = 0$，得到每部 $p^{2k-1}$ 顶点、$p^{3k-2}$ 条边且单向不含 $F_k$ 的关联图；当双向均禁止 $F_k$ 时，对换点与直线后**两次**执行坐标恢复，借助同构与射影变换把第一次恢复出的多重线性方程转化到第二次恢复的点集上，与不可约的 $k^2$ 次方程联立将点数压至 $O_k(q^{2-2/k})$，从而在 $z(n,n,F_k)$ 与 $\mathrm{ex}(n,F_k)$ 之间建立多项式级间隔。

综合来看，这组构造表明二部图 Turán 数与 Zarankiewicz 数的渐近图景远比经典的有理指数与方向不变假设丰富：有限射影几何与有限域上的算术约束可以直接编码进单个禁二部图之中。
