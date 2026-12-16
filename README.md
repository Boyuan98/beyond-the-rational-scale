# Beyond the Rational Scale: Oscillation and Transcendence in Bipartite Turán Numbers
### 《越过有理之阶：二部图 Turán 数的振荡与超越》

[English](#english) · [中文](#中文)

> **Status Notice / 审核与发布声明**
> - **Work 1 (Leading-Coefficient Oscillation)** has been human-verified and posted as preprints on Hexagon: [Single forbidden graph (2612.01416v1)](https://hexagonmath.org/pdf/2612.01416v1) and [Finite forbidden family (2612.00389v1)](https://hexagonmath.org/pdf/2612.00389v1). The Lean 4 formalization for the single-graph result is publicly available under [`lean/coefficient-oscillation-single-graph/`](./lean/coefficient-oscillation-single-graph/).
> - **Work 2 (Exponent Oscillation)** is shared strictly as a **discussion draft**. **Human review and Lean 4 formalization are still in progress**, and working Lean files remain **private**.
> - **Work 3 (Irrational Exponents)** is shared as a **discussion draft**. Its **Lean 4 formalization (`v31`) and `v31.1` supplementary audit** are now completed and publicly available under [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/) (manuscript **human review is still in progress**).
> - **Works 2 and 3 will not be posted to any preprint server while human review is incomplete.**
> - **工作一**（系数振荡）已由人工参与并完成审核，以预印本形式发布于 Hexagon：[单图（2612.01416v1）](https://hexagonmath.org/pdf/2612.01416v1) 与 [有限图族（2612.00389v1）](https://hexagonmath.org/pdf/2612.00389v1)，单图结果的 Lean 4 形式化已公开于 [`lean/coefficient-oscillation-single-graph/`](./lean/coefficient-oscillation-single-graph/)。
> - **工作二**（指数振荡）目前仅作为**讨论稿**公开，**人工审核与 Lean 4 形式化均尚未完成**，相关 Lean 工作文件**暂不公开**。
> - **工作三**（无理数指数）目前作为**讨论稿**公开，其 **Lean 4 形式化证明（`v31`）与 `v31.1` 补充核查包**已完成并公开于 [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/)（论文正文**人工审核仍在进行中**）。
> - **在人工审核完成前，工作二和工作三不会发表在任何预印本网站上。**

---

<a id="english"></a>

## English

### 1. Origins and Historical Context

In extremal graph theory, the Turán number $\mathrm{ex}(n, F)$ is the maximum number of edges in an $n$-vertex simple graph containing no copy of $F$ as a subgraph. While the Erdős–Stone–Simonovits theorem determines $\mathrm{ex}(n, F)$ asymptotically for every non-bipartite graph $F$, the **degenerate (bipartite) regime** has remained far more elusive.

Since the late 1960s, Erdős and Simonovits investigated whether bipartite Turán numbers must still obey clean power laws. In particular, **Erdős Problem #713** ([erdosproblems.com/713](https://www.erdosproblems.com/713); Erdős–Simonovits 1970, 1982; Erdős 1981, 1988; Füredi–Simonovits 2013) asks two foundational questions for every bipartite graph $F$ containing a cycle:

1. **Asymptotic power-law form**: Must there exist $\alpha \in [1, 2)$ and $c > 0$ such that $\mathrm{ex}(n, F) = (c + o(1)) n^\alpha$, or at least the weaker power-law bound $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ (Simonovits 1984)?
2. **Rationality of the exponent**: Whenever $\mathrm{ex}(n, F) = \Theta(n^\alpha)$, must $\alpha$ be rational?

A closely related dual question—the **Rational Exponents Conjecture**—asks whether every rational $r \in (1, 2)$ occurs as a Turán exponent. That conjecture was resolved affirmatively by Bukh and Conlon (2018) for finite forbidden families and by Conlon, Janzer, Jiang, Kim, Lee, Liu, Longbrake, and Yepremyan (2026) for single forbidden graphs. However, realizing every rational exponent leaves open the converse question posed by Erdős Problem #713: *given* a fixed bipartite graph $F$, can its Turán number fail to have a leading coefficient, fail to have a limiting exponent, or converge to an **irrational** exponent?

### 2. The Double Negation of Erdős Problem #713

Taken together, the three works in this repository address—and refute—**both halves** of Erdős Problem #713, progressing from leading-coefficient oscillation to exponent oscillation and finally to irrational Turán exponents:

| # | Work | Status | Target Question in Erdős #713 | Main Result |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Leading-Coefficient Oscillation** | **Human-verified preprints** ([2612.01416v1](https://hexagonmath.org/pdf/2612.01416v1), [2612.00389v1](https://hexagonmath.org/pdf/2612.00389v1)) & **Lean 4 formalized** ([code](./lean/coefficient-oscillation-single-graph/)) | Existence of $c > 0$ in $\mathrm{ex}(n, F) \sim c n^\alpha$ | Constructs infinitely many 2-connected, 2-degenerate bipartite graphs $H_\ell$ ($\ell \ge 58$ even) with $\mathrm{ex}(n, H_\ell) = \Theta(n^{3/2})$ whose ratio $\mathrm{ex}(n, H_\ell)/n^{3/2}$ has $\limsup = \sqrt{3}/2$ (attained iff $n_i \sim 3^{2j_i-1}$) and strictly smaller $\liminf$. |
| **2** | **Exponent Oscillation** | **Discussion draft** (human review and Lean 4 formalization in progress) | Existence of $\alpha$ in $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ and even $n^{\alpha + o(1)}$ | Proposes infinitely many connected $C_4$-free bipartite graphs $F_k$ ($k \equiv 1 \pmod{117}$ large prime) for which $\liminf \frac{\log \mathrm{ex}(n, F_k)}{\log n} \le \beta - \epsilon < \beta = \limsup \frac{\log \mathrm{ex}(n, F_k)}{\log n}$, where $\beta = \frac{3k-234}{2k-117}$. |
| **3** | **Irrational Exponents** | **Discussion draft** (**Lean 4 formalized**: [v31 + v31.1 audit](./lean/irrational-exponent-single-graph/); human review in progress) | Rationality of $\alpha$ when $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ holds | Proposes connected $C_4$-free bipartite graphs $F_k$ ($k \equiv 1 \pmod{117}$ large prime) satisfying $\mathrm{ex}(n, F_k) = \Theta(n^\alpha)$ with the irrational exponent $\alpha = 2 - \frac{k}{2k - 117 - \sqrt{2}/(10^4 k)} \notin \mathbb{Q}$. |

*Note on verification*: Work 1 already provides a complete, human-verified disproof of the asymptotic leading-coefficient part of Erdős #713 (both for finite families and for single graphs), with the single-graph result also verified in Lean 4. For Work 3, the Lean 4 formalization and independent audit (`v31` + `v31.1`) of the existence theorem are now complete and public, while manuscript human review is ongoing. Work 2 remains under both human review and Lean 4 formalization. Once independently human-audited, Works 2 and 3 would strengthen this into a **double negation** of Erdős #713: neither the existence of a limiting exponent nor the rationality of an existing exponent holds in general for bipartite graphs.

### 3. Significance and Technical Progression

A unifying theme across all three works is **algebraic rigidity enforced by a fixed forbidden subgraph**:

- **Work 1 (Additive group rigidity at $n^{3/2}$)**: Near-extremal $H_\ell$-free graphs induce an approximate partial Steiner triple system, from which one recovers an abelian group $K$ of order $(1+o(1))n$ and a subgroup $J$ of order $(1+o(1))\sqrt{3n}$ over $\mathbb{F}_3$. The ratio $|J|^2/|K| \to 3$ forces $n$ close to an odd power of $3$, preventing convergence of $\mathrm{ex}(n, H_\ell)/n^{3/2}$.
- **Work 2 (Field recovery and sparse scale windows)**: Replacing additive groups by incidences in finite projective planes $\mathbb{P}^2(\mathbb{F}_{p^{sk}})$—combined with cyclically invariant complete intersections and a single-graph encoding of bounded algebraic tests—restricts the order of any dense $F_k$-free graph to sparse logarithmic windows, forcing the logarithmic exponent $\log \mathrm{ex}(n, F_k)/\log n$ itself to oscillate.
- **Work 3 (Frobenius eigenlines and Pell approximation)**: Building on the field-recovery and codegree machinery of Work 2, restricting inputs to prescribed Frobenius eigenspaces whose codimension ratios $d/s$ approximate $\xi = \sqrt{2}/(10^4 k)$ via Pell-equation solutions produces a fixed irrational loss in dimension while keeping upper and lower bounds within a constant factor at every sufficiently large order $n$.

Together, these constructions suggest that the asymptotic landscape of bipartite Turán numbers is far richer than the rational-exponent picture: finite projective geometry and arithmetic over finite fields can be encoded directly into a single forbidden bipartite graph.

---

<a id="中文"></a>

## 中文

### 1. 起源与历史脉络

在极值图论中，Turán 数 $\mathrm{ex}(n, F)$ 表示不含图 $F$ 作为子图的 $n$ 阶简单图所能拥有的最大边数。对于非二部图，Erdős–Stone–Simonovits 定理已完全刻画了其渐近行为；但当 $F$ 为 **二部图**（退化情形）时，问题远为困难。

自 20 世纪 60 年代末起，Erdős 与 Simonovits 持续追问：二部图的 Turán 数是否必然服从规整的幂律渐近？其中最具代表性的 **Erdős Problem #713**（[erdosproblems.com/713](https://www.erdosproblems.com/713)；Erdős–Simonovits 1970, 1982；Erdős 1981, 1988；Füredi–Simonovits 2013）对任意含圈二部图 $F$ 提出了两个核心问题：

1. **渐近幂律的存在性**：是否必然存在 $\alpha \in [1, 2)$ 与常数 $c > 0$，使得 $\mathrm{ex}(n, F) = (c + o(1)) n^\alpha$，或者至少满足更弱的幂律形式 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$（Simonovits 1984）？
2. **指数的有理性**：若 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ 成立，指数 $\alpha$ 是否必为有理数？

与之相对的“逆问题”是著名的 **有理指数猜想**：$(1, 2)$ 中的每个有理数是否都能作为某个二部图的 Turán 指数实现？Bukh 与 Conlon（2018）对有限禁图族给出了肯定回答，Conlon、Janzer、Jiang、Kim、Lee、Liu、Longbrake 与 Yepremyan（2026）进一步对单禁图证明了该猜想。但“所有有理数皆可实现”并不等价于 Erdős #713：对一个**给定的**二部图 $F$，其 Turán 数是否可能不存在首项系数、甚至不存在极限指数，或者在极限指数存在时竟为**无理数**？

### 2. Erdős #713 的双重否定

本仓库收录的三份工作层层递进，直指 **Erdős #713 的两个核心命题**，构成对其的“双重否定”：

| 编号 | 工作 | 当前状态 | 针对 Erdős #713 的问题 | 核心结论 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **系数振荡** | **已完成人工审核与单图 Lean 4 形式化**（[单图 2612.01416v1](https://hexagonmath.org/pdf/2612.01416v1) / [有限图族 2612.00389v1](https://hexagonmath.org/pdf/2612.00389v1) / [Lean 4 代码](./lean/coefficient-oscillation-single-graph/)） | $\mathrm{ex}(n, F) \sim c n^\alpha$ 中首项系数 $c > 0$ 是否存在 | 构造无穷多个 2-连通、2-退化二部图 $H_\ell$（偶数 $\ell \ge 58$），满足 $\mathrm{ex}(n, H_\ell) = \Theta(n^{3/2})$，且 $\mathrm{ex}(n, H_\ell)/n^{3/2}$ 的上极限为 $\sqrt{3}/2$（沿 $n_i \to \infty$ 达到当且仅当 $n_i \sim 3^{2j_i-1}$），下极限严格更小。 |
| **2** | **指数振荡** | **讨论稿**（人工审核与 Lean 4 形式化尚未完成） | 极限指数 $\alpha$（乃至 $\mathrm{ex}(n, F) = n^{\alpha+o(1)}$）是否存在 | 提出无穷多个连通无 $C_4$ 二部图 $F_k$（充分大素数 $k \equiv 1 \pmod{117}$），使 $\liminf \frac{\log \mathrm{ex}(n, F_k)}{\log n} \le \beta - \epsilon < \beta = \limsup \frac{\log \mathrm{ex}(n, F_k)}{\log n}$，其中 $\beta = \frac{3k-234}{2k-117}$。 |
| **3** | **无理数指数** | **讨论稿**（**已完成 Lean 4 形式化与 v31.1 补充核查**：[Lean 4 代码与核查包](./lean/irrational-exponent-single-graph/)；论文人工审核尚未完成） | 当 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ 成立时，$\alpha$ 是否必为有理数 | 提出连通无 $C_4$ 二部图 $F_k$（充分大素数 $k \equiv 1 \pmod{117}$），满足 $\mathrm{ex}(n, F_k) = \Theta(n^\alpha)$，且指数 $\alpha = 2 - \frac{k}{2k - 117 - \sqrt{2}/(10^4 k)}$ 为无理数。 |

*审核说明*：工作一已经由人工完成全面审核（且单图结果已完成 Lean 4 形式化验证），正式否定了 Erdős #713 的首项系数渐近部分（涵盖有限图族与单图）。工作三的主定理存在性证明已完成 Lean 4 形式化与独立核查（`v31` + `v31.1`），目前正继续推进论文正文的人工审核；工作二仍处于人工审核与 Lean 4 形式化阶段。一旦独立人工审核全部完成，三份工作将共同构成对 Erdős #713 的完整**双重否定**——既否定“极限指数必然存在”，也否定“存在的指数必为有理数”。
