# Beyond the Rational Scale: Oscillation and Transcendence in Bipartite Turán Numbers
### 《越过有理之阶：二部图 Turán 数的振荡与超越》

[English](#english) · [中文](#中文)

> **Status Notice / 审核与发布声明**
> - **Work 1 (Leading-Coefficient Oscillation)** has been human-verified and posted as preprints: **Single forbidden graph** on [arXiv (2612.24129v1)](https://arxiv.org/abs/2612.24129) / [Hexagon (2612.01416v1)](https://hexagonmath.org/pdf/2612.01416v1), and **Finite forbidden family** on [Hexagon (2612.00389v1)](https://hexagonmath.org/pdf/2612.00389v1). The Lean 4 formalization for the single-graph result is publicly available under [`lean/coefficient-oscillation-single-graph/`](./lean/coefficient-oscillation-single-graph/).
> - **Work 2 (Exponent Oscillation)** is shared strictly as a **discussion draft**. **Human review and Lean 4 formalization are still in progress**, and working Lean files remain **private**.
> - **Work 3 (Irrational Exponents with Asymptotic Leading Coefficients — Erdős #713(ii))** has been posted on [Hexagon (2612.04865v1)](https://hexagonmath.org/2612.04865v1). Its construction and exact limit theorem are **formally verified in Lean 4.36.0** (checked by both the Lean kernel and Nanoda; standard axioms only) under [`lean/irrational-exponent-leading-coefficient/`](./lean/irrational-exponent-leading-coefficient/). Formal checks apply to the Lean declarations; a **manual line-by-line audit of the 54-page English exposition is still pending**. The earlier `v31` + `v31.1` formalization for two-sided $\Theta(n^\alpha)$ bounds remains preserved under [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/).
> - **Work 4 (Zarankiewicz–Turán Orientation Gap)** is shared strictly as a **discussion draft**. **Human review and Lean 4 formalization are not yet completed** (the manuscript includes AI-assisted construction and proof development via OpenAI Codex and awaits full human verification).
> - **Works 2 and 4 will not be posted to any preprint server while human review is incomplete.**
> - **工作一**（系数振荡）已由人工参与并完成审核，以预印本形式发布：**单图**见 [arXiv（2612.24129v1）](https://arxiv.org/abs/2612.24129) / [Hexagon（2612.01416v1）](https://hexagonmath.org/pdf/2612.01416v1)，**有限图族**见 [Hexagon（2612.00389v1）](https://hexagonmath.org/pdf/2612.00389v1)；单图结果的 Lean 4 形式化已公开于 [`lean/coefficient-oscillation-single-graph/`](./lean/coefficient-oscillation-single-graph/)。
> - **工作二**（指数振荡）目前仅作为**讨论稿**公开，**人工审核与 Lean 4 形式化均尚未完成**，相关 Lean 工作文件**暂不公开**。
> - **工作三**（具有渐近主项系数的无理数指数 — Erdős #713(ii)）新版 54 页论文已发布于 [Hexagon（2612.04865v1）](https://hexagonmath.org/2612.04865v1)。其构造与精确极限定理已在 **Lean 4.36.0** 中完成形式化验证（通过 Lean kernel 与 Nanoda 双重检查，仅依赖标准公理），源码公开于 [`lean/irrational-exponent-leading-coefficient/`](./lean/irrational-exponent-leading-coefficient/)。形式化检查仅覆盖 Lean 声明；**54 页英文论文全文的逐行人工核查与独立审校仍在进行中**。早期的双边 $\Theta(n^\alpha)$ 界形式化（`v31` + `v31.1`）仍保留于 [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/)。
> - **工作四**（Zarankiewicz 与二部 Turán 数的方向间隔）目前仅作为**讨论稿**公开，**人工审核与 Lean 4 形式化均尚未完成**（该稿件包含由 OpenAI Codex 辅助完成的构造与证明推演，尚待完整人工核验）。
> - **在人工审核完成前，工作二和工作四不会发表在任何预印本网站上。**

---

<a id="english"></a>

## English

### 1. Origins and Historical Context

In extremal graph theory, the Turán number $\mathrm{ex}(n, F)$ is the maximum number of edges in an $n$-vertex simple graph containing no copy of $F$ as a subgraph. While the Erdős–Stone–Simonovits theorem determines $\mathrm{ex}(n, F)$ asymptotically for every non-bipartite graph $F$, the **degenerate (bipartite) regime** has remained far more elusive.

Since the late 1960s, Erdős and Simonovits investigated whether bipartite Turán numbers must still obey clean power laws. In particular, **Erdős Problem #713** ([erdosproblems.com/713](https://www.erdosproblems.com/713); Erdős–Simonovits 1970, 1982; Erdős 1981, 1988; Füredi–Simonovits 2013) asks two foundational questions for every bipartite graph $F$ containing a cycle:

1. **Asymptotic power-law form (part (i))**: Must there exist $\alpha \in [1, 2)$ and $c > 0$ such that $\mathrm{ex}(n, F) = (c + o(1)) n^\alpha$, or at least the weaker power-law bound $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ (Simonovits 1984)?
2. **Rationality of the exponent (part (ii))**: Whenever $\mathrm{ex}(n, F) \sim c n^\alpha$ holds with $\alpha \in [1, 2)$ and $c > 0$, must $\alpha$ be rational? (Convergence to a positive leading constant is essential here; $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ with irrational $\alpha$ alone would leave this implication open.)

A closely related dual question—the **Rational Exponents Conjecture**—asks whether every rational $r \in (1, 2)$ occurs as a Turán exponent. That conjecture was resolved affirmatively by Bukh and Conlon (2018) for finite forbidden families and by Conlon, Janzer, Jiang, Kim, Lee, Liu, Longbrake, and Yepremyan (2026) for single forbidden graphs. However, realizing every rational exponent leaves open the converse question posed by Erdős Problem #713: *given* a fixed bipartite graph $F$, can its Turán number fail to have a leading coefficient, fail to have a limiting exponent, or converge to an **irrational** exponent?

A companion conjecture of **Erdős and Simonovits** (Füredi–Simonovits 2013, Conjecture 2.12; Dong–Gao–Liu 2025, Conjecture 1.3) asks whether forbidding only a single fixed orientation of a bipartite graph $F=(A,B)$ inside $K_{n,n}$ can change the order of magnitude of the extremal number: must the Zarankiewicz number $z(n, n, F)$ always satisfy $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$ (equivalently $O_F(\mathrm{ex}(n, F))$)? As shown by Dong, Gao, and Liu (2025), this orientation problem is also equivalent to a conjecture on gluing two copies of $F$ at a single vertex (and extends analogously to edge gluing).

### 2. Overview of Results: Erdős #713 and the Zarankiewicz Orientation Conjecture

**Work 1** (part (i)) and **Work 3** (part (ii)) together complete the negative resolution of **both parts** of Erdős Problem #713, **Work 2** investigates the stronger failure of a limiting exponent, and **Work 4** applies the same finite-projective-plane rigidity framework to separate oriented Zarankiewicz numbers from ordinary bipartite Turán numbers by a polynomial factor:

| # | Work | Status | Target Conjecture / Question | Main Result |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **Leading-Coefficient Oscillation** | **Human-verified preprints** ([arXiv:2612.24129v1](https://arxiv.org/abs/2612.24129), [Hexagon 2612.01416v1](https://hexagonmath.org/pdf/2612.01416v1), [2612.00389v1](https://hexagonmath.org/pdf/2612.00389v1)) & **Lean 4 formalized** ([code](./lean/coefficient-oscillation-single-graph/)) | Existence of $c > 0$ in $\mathrm{ex}(n, F) \sim c n^\alpha$ (Erdős #713(i)) | Constructs infinitely many 2-connected, 2-degenerate bipartite graphs $H_\ell$ ($\ell \ge 58$ even) with $\mathrm{ex}(n, H_\ell) = \Theta(n^{3/2})$ whose ratio $\mathrm{ex}(n, H_\ell)/n^{3/2}$ has $\limsup = \sqrt{3}/2$ (attained iff $n_i \sim 3^{2j_i-1}$) and strictly smaller $\liminf$. |
| **2** | **Exponent Oscillation** | **Discussion draft** (human review and Lean 4 formalization in progress) | Existence of $\alpha$ in $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ and even $n^{\alpha + o(1)}$ (Erdős #713) | Proposes infinitely many connected $C_4$-free bipartite graphs $F_k$ ($k \equiv 1 \pmod{117}$ large prime) for which $\liminf \frac{\log \mathrm{ex}(n, F_k)}{\log n} \le \beta - \epsilon < \beta = \limsup \frac{\log \mathrm{ex}(n, F_k)}{\log n}$, where $\beta = \frac{3k-234}{2k-117}$. |
| **3** | **Irrational Exponents with Exact Leading Coefficients** | **Preprint on [Hexagon (2612.04865v1)](https://hexagonmath.org/2612.04865v1)** — [PDF (54 pp.)](./papers/irrational-turan-leading-term.pdf) / [TeX](./papers/irrational-turan-leading-term.tex) & **Lean 4.36.0 verified** ([exact-limit code](./lean/irrational-exponent-leading-coefficient/), checked by Lean kernel & Nanoda; English prose review pending; earlier [v31 + v31.1 $\Theta(n^\alpha)$ audit](./lean/irrational-exponent-single-graph/) preserved) | Rationality of $\alpha$ when $\mathrm{ex}(n, F) \sim c n^\alpha$ holds with $c > 0$ (Erdős #713(ii)) | Constructs infinitely many finite, connected, $C_4$-free bipartite graphs $F$ containing a cycle (sufficiently large prime $k \equiv 1 \pmod{117}$) satisfying $\mathrm{ex}(n, F) \sim c_\alpha n^\alpha$ as $n \to \infty$, with irrational exponent $\alpha = 2 - \frac{k}{2k - 117 - \sqrt{2}/(10^4 k)}$ ($4/3 < \alpha < 3/2$, accumulating at $3/2$) and exact leading coefficient $c_\alpha = \frac{(\alpha - 1)^{\alpha - 1}}{\alpha^\alpha} > 0$. Together with Work 1, this completes the negative resolution of both parts of Erdős #713. |
| **4** | **Zarankiewicz–Turán Orientation Gap** | **Discussion draft** (human review and Lean 4 formalization not yet completed) | Whether $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$ (Erdős–Simonovits Zarankiewicz / gluing conjecture) | Proposes 2-connected $C_4$-free bipartite graphs $F_k$ (prime $k > 10^{38}$, e.g. $k = 2^{127}-1$) with unequal part sizes such that $z(n, n, F_k) = \Omega_k(n^\alpha)$ and $\mathrm{ex}(n, F_k) = O_k(n^\beta)$ for $\alpha = 2 - \frac{k}{2k-1} > \beta = 2 - \frac{k^2}{2k^2-k-1}$, giving $z(n,n,F_k) \ge n^{\epsilon_{F_k}} \mathrm{ex}(n,n,F_k)$ and an analogous polynomial separation for crossed vertex or edge gluing. |

*Note on verification*: Work 1 provides a complete, human-verified disproof of part (i) of Erdős #713 (both for finite families and for single graphs), with the single-graph result posted on arXiv and formalized in Lean 4. Work 3 disproves part (ii) with an exact asymptotic leading coefficient $c_\alpha$, formally verified in Lean 4.36.0 (Lean kernel and Nanoda; standard axioms only), while the 54-page English exposition awaits full manual line-by-line review; together, Works 1 and 3 complete the negative resolution of both parts of Erdős #713. Work 2 remains under both human review and Lean 4 formalization, and Work 4 is currently an unverified discussion draft awaiting full human audit and formalization.

**Work 3 Artifacts & Formal Verification Details** (*Irrational Turán exponents with asymptotic leading coefficients: completing the negative resolution of Erdős Problem 713*, Liying Kang, Yuanpei Wang, and Xiamiao Zhao):
- **Preprint**: [Hexagon 2612.04865v1](https://hexagonmath.org/2612.04865v1) (`math.CO`, Dec 20, 2026, CC BY 4.0).
- **Paper files**: [`papers/irrational-turan-leading-term.pdf`](./papers/irrational-turan-leading-term.pdf) (54 pp.) and [`papers/irrational-turan-leading-term.tex`](./papers/irrational-turan-leading-term.tex) (pdfLaTeX source).
- **Lean 4 project (`exact limit`)**: [`lean/irrational-exponent-leading-coefficient/`](./lean/irrational-exponent-leading-coefficient/)
  - `713-ii-Lean4-source/` — archived project (`leanprover/lean4:v4.36.0`, mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, `PrimeNumberTheoremAnd` / `StrongPNT` commit `471f10c8164d59ed782680c5cd5d884e632e43c9`), verification scripts, `SHA256SUMS`, `nanoda.json`, and `evidence/*.log`.
  - `713-ii-extended-check/Specific.lean` — standalone fixed-witness declarations (`Specific.k`, `Specific.F`, `Specific.least`, `Specific.characterize`, `Specific.fixed_graph`), kept separate from the four-root archived proof export (imports `Exact.Ordinary`).
- **Key declarations**: `Specific.fixed_graph`, `limit_of_strong`, `all_large`, `ordinary`, and `not_erdos_713_ii` (negating the [Formal Conjectures statement of Erdős Problem 713(ii)](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/713.lean)).
- **Proof-export SHA-256 (uncompressed)**:
  - Four main statements: `1d5f25a10696a001611d59f60aeb2d6c322cf14e76b98b51af6e9037b2a4c10f`
  - Including the three specific-witness declarations: `591e6bca4d52262ab8fd8f680ec554dd4124c143d58185cd1d67047be785d548`
- **Checker & axioms**: Proof export checked by both the Lean kernel and Nanoda; uses only `propext`, `Classical.choice`, and `Quot.sound`.
- **Earlier two-sided version (`v31` + `v31.1`)**: [`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/) (establishes $\mathrm{ex}(n, F) = \Theta(n^\alpha)$; kept intact for reference `[17]` in the paper).
- **AI disclosure**: ChatGPT and Codex assisted in developing the argument, writing and checking the Lean 4 code, and preparing the manuscript. Formal checks apply to the Lean declarations; the English exposition awaits independent review.

### 3. Significance and Technical Progression

A unifying theme across all four works is **algebraic rigidity enforced by a fixed forbidden subgraph**:

- **Work 1 (Additive group rigidity at $n^{3/2}$)**: Near-extremal $H_\ell$-free graphs induce an approximate partial Steiner triple system, from which one recovers an abelian group $K$ of order $(1+o(1))n$ and a subgroup $J$ of order $(1+o(1))\sqrt{3n}$ over $\mathbb{F}_3$. The ratio $|J|^2/|K| \to 3$ forces $n$ close to an odd power of $3$, preventing convergence of $\mathrm{ex}(n, H_\ell)/n^{3/2}$.
- **Work 2 (Field recovery and sparse scale windows)**: Replacing additive groups by incidences in finite projective planes $\mathbb{P}^2(\mathbb{F}_{p^{sk}})$—combined with cyclically invariant complete intersections and a single-graph encoding of bounded algebraic tests—restricts the order of any dense $F_k$-free graph to sparse logarithmic windows, forcing the logarithmic exponent $\log \mathrm{ex}(n, F_k)/\log n$ itself to oscillate.
- **Work 3 (Frobenius eigenlines, Pell approximation, and exact leading coefficients)**: Building on the field-recovery and codegree machinery of Work 2, restricting inputs to prescribed Frobenius eigenspaces whose codimension ratios $d/s$ approximate $\xi = \sqrt{2}/(10^4 k)$ via the Pell equation $(10^4 k)^2(d^2 - 1) = 2s^2$ introduces a fixed irrational dimension loss, while a logarithmic derivative and three separating tags prevent an automorphism recovered by bounded tests from hiding unseen eigenvalues. Three doublings in the Pell sequence allow the classical prime number theorem to hit the target line count and exponent accurately enough for the exact limit, finite collinearity-forcing gadgets replace the incidences of the test-encoding graph $H$ to form $F$ and tame large codegrees via weighted closed walks, and comparing each vertex's point and line roles across overlapping local representations rules out conflicting edges so a single optimization yields $c_\alpha = \frac{(\alpha - 1)^{\alpha - 1}}{\alpha^\alpha}$.
- **Work 4 (Asymmetric trace constraints and dual coordinate recovery)**: In $\mathbb{P}^2(\mathbb{F}_{p^k})$, imposing a linear trace condition $\mathrm{Tr}\,\lambda = 0$ on line slopes and a degree-$k^2$ trace condition $\mathrm{Tr}\,f_c(x) = 0$ on point coordinates yields an incidence graph with $p^{2k-1}$ vertices per part and $p^{3k-2}$ edges avoiding $F_k$ in one orientation. When both orientations are forbidden, applying the coordinate-recovery machinery twice—interchanging points and lines between the two applications—forces the same vertices to satisfy both a multilinear equation (from the first recovery) and an incompatible absolutely irreducible degree-$k^2$ equation (from the second), cutting the surviving points to $O_k(q^{2-2/k})$ and yielding a polynomial gap between $z(n,n,F_k)$ and $\mathrm{ex}(n,F_k)$.

Together, these constructions suggest that the asymptotic landscape of bipartite Turán and Zarankiewicz numbers is far richer than the classical rational-exponent and orientation-invariance picture: finite projective geometry and arithmetic over finite fields can be encoded directly into a single forbidden bipartite graph.

---

<a id="中文"></a>

## 中文

### 1. 起源与历史脉络

在极值图论中，Turán 数 $\mathrm{ex}(n, F)$ 表示不含图 $F$ 作为子图的 $n$ 阶简单图所能拥有的最大边数。对于非二部图，Erdős–Stone–Simonovits 定理已完全刻画了其渐近行为；但当 $F$ 为 **二部图**（退化情形）时，问题远为困难。

自 20 世纪 60 年代末起，Erdős 与 Simonovits 持续追问：二部图的 Turán 数是否必然服从规整的幂律渐近？其中最具代表性的 **Erdős Problem #713**（[erdosproblems.com/713](https://www.erdosproblems.com/713)；Erdős–Simonovits 1970, 1982；Erdős 1981, 1988；Füredi–Simonovits 2013）对任意含圈二部图 $F$ 提出了两个核心问题：

1. **渐近幂律的存在性（part (i)）**：是否必然存在 $\alpha \in [1, 2)$ 与常数 $c > 0$，使得 $\mathrm{ex}(n, F) = (c + o(1)) n^\alpha$，或者至少满足更弱的幂律形式 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$（Simonovits 1984）？
2. **指数的有理性（part (ii)）**：若 $\mathrm{ex}(n, F) \sim c n^\alpha$（$\alpha \in [1, 2)$，$c > 0$）成立，指数 $\alpha$ 是否必为有理数？（这里收敛到正的渐近主项常数至关重要；仅给出 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$ 并不能否定该蕴含式。）

与之相对的“逆问题”是著名的 **有理指数猜想**：$(1, 2)$ 中的每个有理数是否都能作为某个二部图的 Turán 指数实现？Bukh 与 Conlon（2018）对有限禁图族给出了肯定回答，Conlon、Janzer、Jiang、Kim、Lee、Liu、Longbrake 与 Yepremyan（2026）进一步对单禁图证明了该猜想。但“所有有理数皆可实现”并不等价于 Erdős #713：对一个**给定的**二部图 $F$，其 Turán 数是否可能不存在首项系数、甚至不存在极限指数，或者在极限指数存在时竟为**无理数**？

此外，**Erdős 与 Simonovits** 还提出了另一项密切相关的猜想（Füredi–Simonovits 2013, Conjecture 2.12；Dong–Gao–Liu 2025, Conjecture 1.3）：对于给定固定二部划分的二部图 $F=(A,B)$，在 $K_{n,n}$ 中**仅禁止 $F$ 的一个方向**得到的 Zarankiewicz 数 $z(n,n,F)$，与**同时禁止两个方向**得到的二部 Turán 数 $\mathrm{ex}(n,n,F)$（等价于普通 Turán 数 $\mathrm{ex}(n,F)$）是否总为同阶，即是否恒有 $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$？Dong、Gao 与 Liu（2025）证明，该猜想等价于两份 $F$ 在单顶点处粘合的极值猜想，并在边粘合情形下有对应版本。

### 2. 成果总览：Erdős #713 的双重否定与 Zarankiewicz 方向猜想

本仓库收录的四份工作一脉相承：**工作一**（part (i)）与**工作三**（part (ii)）合起来完成了对 **Erdős #713 两部分的全部否定解决**；**工作二**进一步研究更强的“极限指数不存在性”；**工作四**将同一套有限射影平面刚性框架延伸至方向问题，给出 Zarankiewicz 数与二部 Turán 数之间的多项式级间隔：

| 编号 | 工作 | 当前状态 | 针对的核心猜想与问题 | 核心结论 |
| :-: | :--- | :--- | :--- | :--- |
| **1** | **系数振荡** | **已完成人工审核与单图 Lean 4 形式化**（单图 [arXiv:2612.24129v1](https://arxiv.org/abs/2612.24129) / [Hexagon 2612.01416v1](https://hexagonmath.org/pdf/2612.01416v1)；有限图族 [Hexagon 2612.00389v1](https://hexagonmath.org/pdf/2612.00389v1)；[Lean 4 代码](./lean/coefficient-oscillation-single-graph/)） | $\mathrm{ex}(n, F) \sim c n^\alpha$ 中首项系数 $c > 0$ 是否存在（Erdős #713(i)） | 构造无穷多个 2-连通、2-退化二部图 $H_\ell$（偶数 $\ell \ge 58$），满足 $\mathrm{ex}(n, H_\ell) = \Theta(n^{3/2})$，且 $\mathrm{ex}(n, H_\ell)/n^{3/2}$ 的上极限为 $\sqrt{3}/2$（沿 $n_i \to \infty$ 达到当且仅当 $n_i \sim 3^{2j_i-1}$），下极限严格更小。 |
| **2** | **指数振荡** | **讨论稿**（人工审核与 Lean 4 形式化尚未完成） | 极限指数 $\alpha$（乃至 $\mathrm{ex}(n, F) = n^{\alpha+o(1)}$）是否存在（Erdős #713） | 提出无穷多个连通无 $C_4$ 二部图 $F_k$（充分大素数 $k \equiv 1 \pmod{117}$），使 $\liminf \frac{\log \mathrm{ex}(n, F_k)}{\log n} \le \beta - \epsilon < \beta = \limsup \frac{\log \mathrm{ex}(n, F_k)}{\log n}$，其中 $\beta = \frac{3k-234}{2k-117}$。 |
| **3** | **无理数指数与精确主项系数** | **已发布于 [Hexagon（2612.04865v1）](https://hexagonmath.org/2612.04865v1)** — [PDF（54 页）](./papers/irrational-turan-leading-term.pdf) / [TeX](./papers/irrational-turan-leading-term.tex) & **Lean 4.36.0 验证完成**（[精确极限源码](./lean/irrational-exponent-leading-coefficient/)，经 Lean kernel 与 Nanoda 双重校验；英文全文待人工逐行核查；早期 [v31 + v31.1 $\Theta(n^\alpha)$ 核查包](./lean/irrational-exponent-single-graph/) 仍予保留） | 当 $\mathrm{ex}(n, F) \sim c n^\alpha$（$c > 0$）成立时，$\alpha$ 是否必为有理数（Erdős #713(ii)） | 构造无穷多个含圈但无 $C_4$ 的有限连通二部图 $F$（充分大素数 $k \equiv 1 \pmod{117}$），满足精确渐近式 $\mathrm{ex}(n, F) \sim c_\alpha n^\alpha$（$n \to \infty$），其中 $\alpha = 2 - \frac{k}{2k - 117 - \sqrt{2}/(10^4 k)}$ 为无理数（$4/3 < \alpha < 3/2$ 且聚于 $3/2$），精确主项系数 $c_\alpha = \frac{(\alpha - 1)^{\alpha - 1}}{\alpha^\alpha} > 0$。与工作一共同完成对 Erdős #713 两部分的全部否定解决。 |
| **4** | **Zarankiewicz 方向间隔** | **讨论稿**（人工审核与 Lean 4 形式化均尚未完成） | 是否恒有 $z(n, n, F) = O_F(\mathrm{ex}(n, n, F))$（Erdős–Simonovits 方向 / 粘合猜想） | 提出部大小不等的 2-连通无 $C_4$ 二部图 $F_k$（素数 $k > 10^{38}$，如 $k = 2^{127}-1$），满足 $z(n, n, F_k) = \Omega_k(n^\alpha)$ 且 $\mathrm{ex}(n, F_k) = O_k(n^\beta)$，其中 $\alpha = 2 - \frac{k}{2k-1} > \beta = 2 - \frac{k^2}{2k^2-k-1}$，从而有 $z(n,n,F_k) \ge n^{\epsilon_{F_k}}\mathrm{ex}(n,n,F_k)$，并对交叉顶点粘合与交叉边粘合给出同等的多项式级分离。 |

*审核说明*：工作一已经由人工完成全面审核（单图结果已发布于 arXiv 并完成 Lean 4 形式化验证），正式否定了 Erdős #713(i)（渐近主项系数存在性，涵盖有限图族与单图）。工作三以精确渐近主项系数 $c_\alpha$ 否定了 Erdős #713(ii)，其构造与极限定理已在 Lean 4.36.0 中通过 Lean kernel 与 Nanoda 双重验证（仅依赖标准公理），但 54 页英文论文全文的逐行人工核查与独立审校仍在进行中；工作一与工作三合起来已完成对 Erdős #713（(i) 与 (ii)）的完整**双重否定**。工作二仍处于人工审核与 Lean 4 形式化阶段；工作四目前为尚未完成人工审核与形式化的讨论稿，旨在以多项式级间隔否定 Erdős–Simonovits 的 Zarankiewicz 方向猜想。

**工作三文件与形式化核验明细**（*Irrational Turán exponents with asymptotic leading coefficients: completing the negative resolution of Erdős Problem 713*，Liying Kang, Yuanpei Wang, Xiamiao Zhao）：
- **预印本**：[Hexagon 2612.04865v1](https://hexagonmath.org/2612.04865v1)（`math.CO`，2026 年 12 月 20 日，CC BY 4.0）。
- **论文文件**：[`papers/irrational-turan-leading-term.pdf`](./papers/irrational-turan-leading-term.pdf)（54 页）与 [`papers/irrational-turan-leading-term.tex`](./papers/irrational-turan-leading-term.tex)（pdfLaTeX 源码）。
- **Lean 4 工程（精确极限版）**：[`lean/irrational-exponent-leading-coefficient/`](./lean/irrational-exponent-leading-coefficient/)
  - `713-ii-Lean4-source/`：主工程（`leanprover/lean4:v4.36.0`，mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`，`PrimeNumberTheoremAnd` / `StrongPNT` commit `471f10c8164d59ed782680c5cd5d884e632e43c9`）、复现脚本、`SHA256SUMS`、`nanoda.json` 及 `evidence/*.log`。
  - `713-ii-extended-check/Specific.lean`：独立于四根归档导出的具体见证文件（含 `Specific.k`、`Specific.F`、`Specific.least`、`Specific.characterize`、`Specific.fixed_graph`，依赖 `Exact.Ordinary`）。
- **核心声明**：`Specific.fixed_graph`、`limit_of_strong`、`all_large`、`ordinary` 与 `not_erdos_713_ii`（否定 [Formal Conjectures 中的 Erdős Problem 713(ii) 命题](https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/713.lean)）。
- **未压缩 proof export SHA-256**：
  - 四项主声明：`1d5f25a10696a001611d59f60aeb2d6c322cf14e76b98b51af6e9037b2a4c10f`
  - 加入具体见证三项声明后：`591e6bca4d52262ab8fd8f680ec554dd4124c143d58185cd1d67047be785d548`
- **校验器与公理**：proof export 经 Lean kernel 与 Nanoda 双重检查，仅依赖 `propext`、`Classical.choice` 与 `Quot.sound`。
- **早期双边估计版（`v31` + `v31.1`）**：[`lean/irrational-exponent-single-graph/`](./lean/irrational-exponent-single-graph/)（证明 $\mathrm{ex}(n, F) = \Theta(n^\alpha)$，保留以对应论文参考文献 `[17]`）。
- **AI 使用说明**：ChatGPT 与 Codex 协助了论证推导、Lean 4 代码编写与检查及稿件撰写；形式化检查仅覆盖 Lean 声明，英文全文仍待独立审校。

### 3. 学术意义与技术演进

贯穿四份工作的核心主线，是**由单个禁子图强制诱发的代数刚性**：

- **工作一（$n^{3/2}$ 阶的加群刚性）**：近极值不含 $H_\ell$ 的图诱导出近似部分 Steiner 三元系，从而恢复出 $\mathbb{F}_3$ 上阶为 $(1+o(1))n$ 的阿贝尔群 $K$ 及其阶为 $(1+o(1))\sqrt{3n}$ 的子群 $J$。比值 $|J|^2/|K| \to 3$ 迫使 $n$ 接近 $3$ 的奇次幂，阻止 $\mathrm{ex}(n, H_\ell)/n^{3/2}$ 收敛。
- **工作二（有限域恢复与稀疏尺度窗口）**：将加群替换为有限射影平面 $\mathbb{P}^2(\mathbb{F}_{p^{sk}})$ 中的关联结构，结合循环不变完全交与有界代数测试的单图编码，将稠密无 $F_k$ 图的阶数限制在稀疏对数窗口内，迫使对数指数 $\log \mathrm{ex}(n, F_k)/\log n$ 自身发生振荡。
- **工作三（Frobenius 特征线、Pell 逼近与精确主项系数）**：在工作二的域恢复与共度控制框架上，将输入限制在指定的 Frobenius 特征子空间中，通过 Pell 方程 $(10^4 k)^2(d^2 - 1) = 2s^2$ 令余维比 $d/s$ 逼近 $\xi = \sqrt{2}/(10^4 k)$，并借助对数导数与三个分离标签排除有界测试下“隐藏未见特征值”的可能；利用 Pell 序列的三次倍增配合经典素数定理同时控制指数误差与线数对数误差。图论上用强制共线构型替换测试编码图 $H$ 的关联边得到禁图 $F$，以加权闭路法控制大共度；最后在重叠的局部表示之间比较同一顶点作为“点”与“线”的双重角色以排除冲突边，从而通过一次最优化得到精确主项系数 $c_\alpha = \frac{(\alpha - 1)^{\alpha - 1}}{\alpha^\alpha}$。
- **工作四（非对称迹条件与双次坐标恢复）**：在 $\mathbb{P}^2(\mathbb{F}_{p^k})$ 中对直线斜率施加线性迹条件 $\mathrm{Tr}\,\lambda = 0$、对点坐标施加 $k^2$ 次多项式迹条件 $\mathrm{Tr}\,f_c(x) = 0$，得到每部 $p^{2k-1}$ 顶点、$p^{3k-2}$ 条边且单向不含 $F_k$ 的关联图；当双向均禁止 $F_k$ 时，对换点与直线后**两次**执行坐标恢复，借助同构与射影变换把第一次恢复出的多重线性方程转化到第二次恢复的点集上，与不可约的 $k^2$ 次方程联立将点数压至 $O_k(q^{2-2/k})$，从而在 $z(n,n,F_k)$ 与 $\mathrm{ex}(n,F_k)$ 之间建立多项式级间隔。

综合来看，这组构造表明二部图 Turán 数与 Zarankiewicz 数的渐近图景远比经典的有理指数与方向不变假设丰富：有限射影几何与有限域上的算术约束可以直接编码进单个禁二部图之中。
EOF

