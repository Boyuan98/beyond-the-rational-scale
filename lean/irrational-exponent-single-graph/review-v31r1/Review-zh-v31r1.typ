#set document(title: "单个禁止图的无理 Turán 指数｜Lean 4 证明与独立核查")
#let ink = rgb("#172e41")
#let teal = rgb("#006c66")
#let grey = rgb("#506375")
#let pale = rgb("#eaf4f1")
#let warn = rgb("#9d461a")
#let sans = ("Noto Sans", "Noto Sans CJK SC")
#let serif = ("Libertinus Serif", "Noto Serif CJK SC")
#let mono = ("DejaVu Sans Mono", "Noto Sans Mono CJK SC")
#set page(paper:"a4",margin:(top:24mm,bottom:22mm,left:21mm,right:21mm),
  header: context [
    #set text(font:sans,size:8.8pt,fill:grey)
    #text(weight:"bold", fill:teal)[极值图论  /  形式化证明] #h(1fr) Single forbidden graph   ·   Lean 4.36.0
    #v(3pt)
    #line(length:100%,stroke:0.5pt+rgb("#c9d8de"))
  ],
  footer: context [
    #line(length:100%,stroke:0.5pt+rgb("#c9d8de"))
    #v(2pt)
    #set text(font:sans,size:8.65pt,fill:grey)
    44 页英文讨论稿  ·  Theorem 1.1   #h(1fr)
    #text(fill:ink,weight:"bold")[#counter(page).display("1")  /  #counter(page).final().first()]
  ])
#set text(font:serif, size:11.8pt,lang:"zh",fill:ink)
#set par(justify:false,leading:0.91em,spacing:1.05em)
#show strong: set text(font:sans,weight:650)
#show math.equation.where(block:true): set block(above:7pt,below:7pt)
#show raw: set text(font:mono,size:8.25pt,fill:rgb("#164253"))
#show raw.where(block:true): it => block(width:100%, inset:(x:9pt,y:7pt),above:7pt,below:7pt,fill:rgb("#f2f6f8"),radius:3pt)[#set par(leading:0.52em);#it]
#show link: set text(fill:teal)
#show heading.where(level:1): set text(font:sans, size:19.2pt,weight:"bold",fill:ink)
#show heading.where(level:2): set text(font:sans, size:12.6pt,weight:"bold",fill:teal)
#show heading.where(level:1): set block(above:4pt,below:9pt)
#show heading.where(level:2): set block(above:12pt,below:6pt)
#let top(k, t, l) = [
  #text(font:sans,size:9.4pt,weight:640,fill:teal)[#k] #h(1fr) #text(font:sans,size:8.7pt,fill:grey)[#l]
  #v(6pt)
  #heading(level:1)[#t]
  #v(3pt)
]
#let note(body) = block(width:100%, fill:pale, inset:(x:11pt,y:9pt), radius:3pt, above:9pt,below:8pt)[#set text(size:10.9pt);#body]
#let warnbox(body) = block(width:100%, fill:rgb("#fcf2e8"), inset:(x:11pt,y:9pt),radius:3pt, above:9pt,below:8pt)[#set text(fill:rgb("#753b1a"),size:10.3pt);#body]
#let sma(body) = block(width:100%)[#set text(font:sans, size:9.2pt, fill:grey);#set par(leading:0.81em);#body]
#let good = text(font:sans,weight:"bold",fill:teal)[已机验]
#let paper = text(font:sans,weight:"bold",fill:grey)[纸面核查]
#let todo = text(font:sans,weight:"bold",fill:warn)[待建]
#let code(body) = raw(body,block:true)
#let sig(body) = block(width:100%, inset:(x:10pt,y:7pt), radius:3pt, fill:rgb("#f1f6f8"))[#set text(font:sans,size:9.5pt);#set par(leading:0.57em);#text(weight:"bold",fill:teal)[核查入口]  #body]

#let route(body) = block(width:100%, inset:(x:10pt,y:8pt), radius:3pt, fill:rgb("#f1f6f8"))[#set text(font:sans,size:9.4pt);#set par(leading:0.68em);#body]
#let lab(x) = text(font:sans,size:9.0pt,weight:"bold",fill:teal)[#x]

#text(font:sans,size:10.2pt,weight:660,fill:teal)[Lean 4 证明与独立核查　/　修订报告 v31.1]
#v(10pt)
#text(font:sans,size:24.5pt,weight:710)[单个禁止图的无理 Turán 指数]
#v(5pt)
#text(font:serif,size:14.2pt,style:"italic")[An irrational Turán exponent for a single forbidden graph]
#v(5pt)
#text(font:sans,size:9.7pt,fill:grey)[原件　44 页英文 Discussion draft　　　目标　Theorem 1.1　　　版本　Lean 4.36.0]
#v(14pt)
#note[*结论*　已经用 Lean 证明原稿主定理陈述的全阶数双边界。每个充分大的素数 $k equiv 1 mod 117$ 都给出一张固定的有限连通二部图 $F_k$，它含圈且无四圈。对所有充分大的整数 $n$，
$ "ex"(n,F_k)=Theta(n^alpha), quad alpha=2-k/(2k-117-sqrt(2)/(10^4 k)). $
$alpha$ 无理且在 $(1,3/2)$ 内。宿主遍历所有简单图，计数单位是无向边。]

== 何处沿用了原稿，何处作了改动

保留局部检验到单个禁止图的编码、从宿主恢复域与算术数据、高共度的配对及临界删除。三者都进入了最终证明项。逐节审查没有找到推翻主张的反例。删去求值点数假设后的一个小域反例说明，局部算术步骤确有不可省的条件。

几何下界允许各模型选择一个共同水平，同一模型的所有点必须使用同一水平。由此改用鸽巢计数，并在上界证明两个不同水平的射影分离。算术下界允许素数幂作较小基域的阶，把增长模数的素数分布问题转为普通定量素数定理。

#warnbox[*结论的边界*　两处改动后先重新定图，再对同一张图证明上下界。机验没有逐行覆盖原稿的固定代数簇、Lang–Weil 及 Siegel–Walfisz 论证，也没有认定原稿预先选定的某张图必然与新图相同。双边常数界不推出首项系数存在。]

== 如何开始复核

先看 `SharpCheck.lean` 里展开的主命题，再读只导入 mathlib 的 `Audit/PublicQuestion.lean`。它把图的包含写成保持边的单射。`Audit/OrdinaryHosts.lean` 证明每个足够大阶数上都有下界见证，并在任意边数超过上界的宿主里给出一份拷贝。

#sma[本报告及形式化重建由 AI 完成。数学陈述和证明项已经过下文列明的软件检查。没有据此宣称完成人工同行评审。原始讨论稿未被修改，也未曾在此工作中对外发布。]

#sma[修订说明　37–38 页区分原稿中重选共同点的论证与主证书中实际的三次分组。第 49 页给出单独机验的重数公式和删重反例。主定理、Lean 主项目与主证书均未更改。]

#route[*阅读路径*　2–5 页核对命题和归约　　6–19 页算术、模型与覆盖　　20–29 页单图编码　　30–41 页高共度配对　　42–45 页共同水平构造　　46–49 页证明依赖、复跑与补充核查]

#pagebreak()

#set text(size:11.15pt)
#set par(leading:0.90em)
#top[核查范围  /  §§1–2][先固定图，再让阶数增长][TeX 94–117，200–221，282–341]

这份审计只针对新上传的英文 Discussion draft，题为 #emph[An irrational Turán exponent for a single forbidden graph]。以 TeX 物理行号定位。没有从其他稿本移入前提或证明。

#sma[
PDF　`irrational-exponents.pdf`　44 页，629,363 字节

`libfile_fde3_f-09c685306aa48191a788ea08886d4706_b330f75cfc688191ac1713f5e265a20c`

SHA-256　`4072cf08d761733c33f063f1a96ab6dbc97a22c9742250dbe1bed1c13a63f8e0`

TeX　`irrational-exponents.tex`　3,348 行，151,159 字节

`libfile_fde3_f-10fda8f1b9088191baa83222f51372f4_b330f75cfc688191ac1713f5e265a20c`

SHA-256　`434f008b5b6d180a91ce0c46546003bf2c711b024271f444951fccab6d75a858`
]

在独立目录用 pdfLaTeX 连编三遍，关闭 shell escape。重编文件为 526,563 字节。两份 PDF 的 44 页逐页提取文本、解压页面内容流、链接数量和 144 dpi 的 RGB 像素全部一致。文件整体字节不同，页面实质内容吻合。逐页散列存于复现包。原件保持不变。

== 定理的量词顺序

记 $xi=sqrt(2)/(10^4 k)$，$D=2k-117-xi$，$alpha=2-k/D$。主定理的量词次序为
$ exists K thin forall k>K, quad (k " 为素数" and k equiv 1 mod 117) ==> $
$ exists m,F,c,C,n_0, quad "Shape"(F) and c,C>0 and forall n>=n_0,
    quad c n^alpha <= "ex"(n,F) <= C n^alpha. $
这里 $F$ 在 $m$ 个点上，连通、二部、无四圈且有圈。`SimpleGraph.extremalNumber` 在 `Fin n` 上对所有无 $F$ 的简单图取最大边数。`F.Free G` 排除 `F.Copy G`，只要求保边与顶点单射，允许出现额外边。

#code("def Shape {V : Type*} (F : SimpleGraph V) : Prop :=\n  F.Connected ∧ F.IsBipartite ∧ (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic\n\ndef SharpAt (k : ℕ) : Prop :=\n  ∃ m : ℕ, ∃ F : SimpleGraph (Fin m), Shape F ∧\n    Lower (ex F) (alpha k) ∧ Upper (ex F) (alpha k)")

#note[*已实现的三种表述*　`Result.theorem_1_1` 覆盖每个充分大的合格素数。`Result.one_graph` 取一张图。`Result.arbitrarily_close` 允许预先指定 $b<3/2$ 和素数下限，再取 $b<alpha<3/2$ 的例子。]

#good　`choose_k` 对任意阈值 $K$ 给出大于它且模 117 余 1 的素数。特殊剩余类 1 可直接用 `Nat.exists_prime_gt_modEq_one`。无需先计算一个巨大素数。算术上 $k>=119$ 足以给出指数区间，图论阈值另有来源。仅验证 $k>10^40$ 不能替代对所有后续阈值的证明。

== 有理性的两个方向

“每个有理数能否实现”讨论给定指数找图。即使每个合适的有理数都能实现，也不排除另有图的指数无理。此稿证明后者确实发生。#link("https://github.com/google-deepmind/formal-conjectures/blob/main/FormalConjectures/ErdosProblems/713.lean")[Formal Conjectures 的 Erdős 713(ii)] 还以 $"ex"(n,F) ∼ c n^alpha$ 且 $c>0$ 为前提。本证只给出 $Theta$，未给出正首项极限，故不足以据此回答该版本的问题。

#pagebreak()

#set text(size:11.8pt)
#set par(leading:0.91em)
#top[定理核对  /  §1][用普通图语言重述主命题][TeX 94–117]

#code("theorem theorem_1_1 :\n    ∃ K : ℕ, ∀ k : ℕ, K < k → k.Prime → k ≡ 1 [MOD 117] →\n      let a := 2 - (k:ℝ) / (2 * (k:ℝ) - 117 - Real.sqrt 2 / (10^4 * (k:ℝ)))\n      Irrational a ∧ 1 < a ∧ a < 3/2 ∧\n      ∃ (m : ℕ) (F : SimpleGraph (Fin m)), F.Connected ∧ F.IsBipartite ∧\n        (cycleGraph 4).Free F ∧ ¬ F.IsAcyclic ∧\n        ∃ (c C : ℝ) (n₀ : ℕ), 0 < c ∧ 0 < C ∧ 1 ≤ n₀ ∧\n          ∀ n : ℕ, n₀ ≤ n →\n            c * (n:ℝ)^a ≤ (extremalNumber n F:ℝ) ∧\n            (extremalNumber n F:ℝ) ≤ C * (n:ℝ)^a")

这是 `Turaudit.Result.theorem_1_1` 的完整陈述。`a` 的类型是实数。指数里的 $k$ 先转到实数域，$117$ 没有在自然数中作截断减法。两个幂使用实数幂运算。图的顶点类型是 `Fin m`，阶数 $n$ 只出现在最后一个全称量词下。不存在一个额外的解析或组合假设。

== 再去掉极值数记号

`PublicQuestion.lean` 直接定义一个命题，只依赖 mathlib。给定 $n$，用下式表示一份拷贝
$ exists f : "Fin" m -> "Fin" n, quad f " 单射", quad
  forall x y, quad x y in E(F) ==> f(x) f(y) in E(G). $
`copy_iff` 在两个方向转换这份数据和 `SimpleGraph.Copy`，不需要任何公理。若 $F$ 含圈，它有边，空图可行。`attained` 用有限最大值取得一张极值图。这就能保留下界里原有的正数 $c$。

#route[*下界*　每个 $n>=n_0$ 都存在一张 $n$ 点图 $G$，它没有上述单射，且 $e(G)>=c n^alpha$。

*上界*　任意 $n$ 点图 $G$，若 $e(G)>C n^alpha$，则有上述单射。这里 $G$ 完全任意，二部化是上界证明中的操作。]

#good　`Result.ordinary_hosts : OrdinaryProblem` 还把“有圈”写为某条闭游走满足 `IsCycle`，把无四圈写成不存在四点圈的保边单射。见 `HostCheck.lean`。

== 怎样防止把另一个命题误当作目标

`SharpCheck.lean` 不打开项目命名空间，以 `k % 117 = 1` 和 `¬ ((cycleGraph 4) ⊑ F)` 表示两个条件，将结论命名为 `independent_statement`，用主定理直接填入。Lean 必须确认类型相同。这一步检查两种记号的对应，证明来源仍是同一条定理。

#code("theorem copy_iff {m n : ℕ} (F : SimpleGraph (Fin m)) (G : SimpleGraph (Fin n)) :\n    F ⊑ G ↔ ∃ f : Fin m → Fin n, Function.Injective f ∧\n      ∀ x y, F.Adj x y → G.Adj (f x) (f y)")

#note[上面只要求原图的一条边映成宿主的一条边。逆向没有条件。这一区别在推广到一般宿主以及最终的补孤立点步骤中都必须保留。]

#good　`Consequences.lean` 中的 `Result.same_graph_limits` 还在同一组存在量词中给出两边界、对数极限和对任意实数 $b eq.not a$ 的比较。当 $b>a$ 时，$"ex"(n,F)/n^b$ 趋于零。当 $b<a$ 时，它趋于正无穷。对每个有理数必居其一。

#pagebreak()

#top[依赖关系  /  §2][定图之后再取极限][TeX 200–341]

先在 $k$ 上证明充分大的统一结论 `Mass.eventually_law`。给定一个满足阈值、为素数且模 117 余 1 的 $k$，选择循环不变整系数系统 $f$、特征下界 $c_0$ 和局部一致性预算 $b$。设 $Y$ 是“存在共同水平”，模型类由 $Y$ 和相应域塔定义。把有限检验清单写入 $H$，再添上控制高共度的图块成为 $F$。

#code("PlaneModel.fixed hk (Level.same f c) b")

上式是上下界共用的图。选图时不需要知道宿主阶数、Pell 近似的编号、素数幂或水平值。图是一个有限对象，Lean 证明存在性，并未展开巨大的邻接表。

== 三项输入实际在哪里合并

#code("theorem all : ∀ᶠ k : ℕ in atTop, Admissible k →\n    ∃ (m : ℕ) (F : SimpleGraph (Fin m)),\n      Core.Outcome F k ∧\n      (∀ δ : ℝ, 0<δ → Lower (ex F) (alpha k-δ)) ∧\n      (UniformWindow k ∨ Aux.OrdinaryPNT → Lower (ex F) (alpha k))")

*存在供给。* `Level.lower` 先给统一避图的模型，再调用固定模数估计得到任意损失的下界。精确下界走 `Aux.lower`。上面最后一项有前提，最终由已证明的 `Aux.ordinary` 从右边满足该析取。

*上界计数。* `Projective.goal` 给出刚性，经 `Project.Rigidity.counting` 得到计数。`Certificate.read` 从禁止图导出一致配置。二者在 `PlaneModel.Ready.result` 及 `Catalog.result` 作用于同一类。

*共度清理。* 记 $S_T$ 为共度至少 $T$ 的相异有序点对的共度之和。`Mass.Law.draw` 在 $T=2$ 时给出无 $H$ 的子图，满足 $S_2<N^(4-delta)$，$delta=k^(-1/4)$。它仍可能有四圈。`Mass.Law.upper_two` 用第 20 页的表，只对筛出的轻点对使用共邻点唯一性。原稿取 $T=1000v(F)$。

#note[实际证明项的引用可从 `ProofPaths.md` 逐条回溯。仅有 `import`、结构体定义或条件推论，都不足以认定该输入已经提供。]

== 有最大度限制时的上界

令 $N=sqrt(n)$，$eta=k^(-1/2)$，$ell=k-117$，$gamma=1/(20k^2)$。置 $nu=(ell-xi)/k$，$beta=ell/k-gamma$。已有 $0<beta<nu$、$(2-alpha)nu=alpha-1$ 及 $(1-eta)/2<alpha-1$。对最大度受限的无 $F$ 二部子图 $J$，反设 $e(J)>4 n^alpha$，令 $E=4e(J)$，$h=E/(8n)$，则
$ h>2n^(alpha-1), quad q<=2n/h<n^(2-alpha), quad q^beta+1<=q^nu<h/2. $
这里 $q$ 是恢复域的阶。最后一步用 $q>=n^0.49$，统一满足所有固定阈值。点、线各至少 $h q/2$，指定线含至少 $h/2$ 个点。计数给出 $h q/2<=abs(cal(L))<=q^(1+nu)$，矛盾。

#pagebreak()

#top[普通宿主的上界  /  §2.3][用强归纳替换创纪录子列][TeX 364–382]

#good　这一步已经处理实际的 `SimpleGraph` 和普通极值函数。只假设上一页在最大度受限时所得的上界、$F$ 的形状及 $1<a<1+d$。取 $a=alpha$ 和 $d=(1+eta)/2$。这里必须保留二分之一，因为 $N=sqrt n$。

#code("def BoundedAt (F : SimpleGraph W) (a d : ℝ) (n : ℕ) : Prop :=\n  ∀ J : SimpleGraph (Fin n), F.Free J → J.IsBipartite →\n    (∀ x, J.degree x ≤ cap n d) → (J.edgeFinset.card:ℝ) ≤ 4*(n:ℝ)^a\n\ntheorem uncap (hF : Shape F) (ha : 1 < a) (had : a < 1+d)\n    (hB : ∀ᶠ n in atTop, BoundedAt F a d n) :\n    ∃ C : ℝ, 16 ≤ C ∧ ∀ n : ℕ, 0 < n → ex F n ≤ C*(n:ℝ)^a")

== 取割与饱和点

给定任意无 $F$ 的 $G$，对每条边翻转一个端点的布尔颜色，配对得到 $e(G)<=2e(B)$ 的二部子图 $B$。取极大 $J subset.eq B$，使每个度数至多 $D_0=floor(n^d)$。每条漏边至少有一端在饱和点集 $S$，否则可再添边。记 $s=abs(S)$，$e=e(B)-e(J)$，则
$ s D_0<=2e(J)<=8 n^a, quad s=o(n). $
$s=0$ 时 $e=0$，没有除零操作。比值收缩可由一个固定常数 $q>2$ 控制。取 $q^(a-1)>=4 dot 2^a$。当 $n$ 足够大时，$D_0>=n^d/2$ 和 $n^(1+d-a)>=16q$ 共同给出 $s q<=n$。

== 允许重叠的精确抽样

从全部 $n$ 个顶点取大小 $s$ 的集合 $Y$。每条漏边选取一个端点，使得只要该点在 $Y$，整条边就位于 $S union Y$。该点有 $binom(n-1,s-1)$ 个这样的样本。诱导图至多有 $2s$ 点，可以补孤立点，因为 $F$ 没有孤立点。对全部 $Y$ 双计，当 $s>0$ 时有
$ e binom(n-1,s-1)<=binom(n,s) f(2s), quad s e<= n f(2s), quad f(n)="ex"(n,F). $

对所有较小的正阶数用归纳假设。若 $s>0$，则 $2s<n$，而且
$ 4 n (2s)^a <= s n^a, quad e<=C n^a/4. $
因此 $e(G)<=8 n^a+C n^a/2<=C n^a$，只需 $C>=16$ 并吸收有限个初值。

#note[`CutCap`、`Sampling`、`Contraction`、`Upper` 实现了以上改写。原稿的创纪录子列论证也成立。这个版本将浮动极值比和抽样期望都换成了显式的有限不等式。]

#pagebreak()

#top[算术恢复  /  §3.1，§3.3][怎样在常数次测试中读出一个整数][TeX 384–437，488–568，609–624]

固定 $C=10^4 k$、$B=10 C^2+10$。模型用 $(3+2 sqrt 2)^j=d_j+t_j sqrt 2$ 和 $s_j=C t_j$。从 $j=1$ 开始使用。代码中 $j=0$ 是递推初值 $(1,0)$。对所有 $j>=1$ 有
$ 0<d_j<s_j, quad 3s_j<=s_(j+1)<=6s_j, quad
  0< d_j/s_j - xi = 1/(s_j^2(d_j/s_j + xi)) <= 1/(xi s_j^2). $
#good　`pell_pow`、`scaled_norm`、`pell_error`、`choose_period`。对任意 $J>=1$ 和实数 $x>=s_J$，可以选 $j>=J$ 使 $s_j<=x<6s_j$，下标不随之后的素数选取改变。

== 模型中的特征空间与恢复时的区别

在原稿的素域模型里 $s divides p-1$。循环群判据给出 $z^(p-1)=lambda$ 有非零解当且仅当 $lambda^s=1$，各条特征线相异，故张成扩张。恢复时设 $H_0="Fix"(sigma_0)$，$h=abs(H_0)$，$A=[L_0:H_0]$，$s'=abs(Lambda_0)$。此时只有 $s' divides A$。不能预先把 $s'$ 换成 $A$。#good　`visible_dvd` 与 `frob_card` 分别证明两侧结论。模型端可直接取 Frobenius 线性算子的最小多项式 $Z^s-1$，从其根获得特征向量。

#good　`image_trace` 和 `characteristic`。由 $sigma_0-1$ 的核为基域、迹满射及秩零化度公式，像恰为迹零子空间。见证 $sigma_0(y)-y=1$ 在模型中不可能，转移得 $A dot 1 != 0$。若 $sigma_0 z=lambda z$ 且 $z!=0$，对 $T_0="Tr"/A$ 有
$ sigma_0 v=lambda v, quad x-v=(sigma_0-lambda)y " 对某个 " y
  quad <==> quad v=z T_0(x/z). $
`project` 在没有完全分裂假设时证明了这一等价。显式换元是 $y mapsto lambda y/z$。为读 $f(lambda)=P_lambda(w)/P_lambda(a)$，先用 $P_lambda(a)=0$ 会导致的单个线性方程解排除零分母。

== 正确的量词与绕回

每次读数只涉及一个固定元、非零特征向量、两个投影和一个商。共同检验两次读数便得到 $f(1)=0$ 及 $f(g lambda)=f(lambda)+1$，后式排除 $lambda=g^(-1)$。若有轨道不经 $1$，也不经 $g^(-1)$，绕一周推出 $"ord"(g) dot 1=0$，与它整除 $h-1$ 冲突。归纳在恢复出的域内执行，见证无需携带整条轨道。

#good　`Reading.generator`、`read_power`、`wrap` 和 `char_size`。令 $S=f(g^(-1))+1$。两组三元组即可检验 $f(lambda)+S f(mu)+j S^2$ 在 $0<=j<B$ 单射。其值落在素域内，故 $p>=B(s')^2$。`lift_norm` 将模 $p$ 等式提升为整数等式，因为两边分别小于 $p$。再由 $C^2(d')^2=2(s')^2+C^2$ 得 $d'/s'>xi$。

#good　`Readout.recover` 把特征值对齐、编码非零、Pell 提升、所有行和所有缺失投影从同一个 `Accepts` 引出。每个失败事件有固定成本。所需一致性预算 `required k` 先于域和输入表。

#pagebreak()

#top[迹与整除  /  §3.2–3.3][把点值等式提升成多项式等式][TeX 439–465，583–618]

令 $z!=0$ 满足 $sigma z=g z$，$g$ 的阶为 $s$，$z^s=c$ 在基域。共轭 $g^i z$ 在 $0<=i<s$ 两两不同，故 $z$ 的首一最小多项式为 $Z^s-c$，该二项式不可约。此论证在恢复域也成立，只须把 $s$ 换为 $s'$。它不以 $s'=A$ 为前提。

#good　`binomial_minpoly` 通过根数下界及最小多项式的整除性证明上述结论。`base_denominator` 排除了所有 $b^s-c=0$。另一个分母 $b-x$ 由 $x$ 不在基域保障。对 $T="Tr"/A$，
$ B_u(Z)=sum_(i=0)^(s-1) T(u z^i) Z^(s-1-i), quad
   B_u(b)=(b^s-c)T(u/(b-z)). $
`numerator_eval` 证明等式，`prescribe` 用 $z^(-i)$ 的迹坐标实现任意次数低于 $s$ 的分子。此处的模型有 $s=A$。回收阶段仅需前一等式，不需分子任意可指定。

== 模型端的一种短写法

原稿以全部共轭的乘积 $N_x$ 处理重复根。即使 $x$ 的次数 $t$ 严格小于扩张次数，该乘积仍可按因子求导。`product_derivative` 不要求因子相异。也可以只用首一最小多项式 $M=M_x$，将其补到次数 $s$，取
$ Q=Z^(s-t) M, quad B_v=Q-(Z^s-c), quad B_u=t^(-1)Z^(s-t) M'. $
因为 $t divides A$ 且 $A$ 在域中非零，$t$ 可逆。两分子次数都小于 $s$。`resolvent` 由单扩张及迹的传递性证明 $M'(b)=t T((b-x)^(-1))M(b)$。相乘、消去 $b^s-c$ 即得
$ T((b-x)^(-1)) (1+T(v/(b-z))) = T(u/(b-z)). $
#good　`row_slots` 按此短写法构造 $u,v$。它给出满足相同测试的备选表，不要求两个版本所取的 $u,v$ 相等。其余章节只用测试性质和每个输入有固定的一行。

== 恢复端的顺序不可倒置

从同一行取 $u_x,v_x$，再对每个 $b in H_0$ 单独测试。实现这些测试的赋值可以改变，恢复域中的这两项不能随 $b$ 改变。清分母后，
$ M'_x (Z^(s')-z^(s')+ B^0_(v_x))=t M_x B^0_(u_x). $
两边次数至多 $t+s'-1$，严格小于 $h$ 才能据点值作恒等推断。有限域可分性给出 $gcd(M_x,M'_x)=1$，故 $M_x$ 整除括号内的首一次数 $s'$ 的多项式，得到 $t<=s'$。`interpolation` 和 `degree_from_trace` 在 Lean 中保留了严格的求值点数条件。

#route[*从局部到整体的顺序*　`Readout.row_test` 为每个 $x$ 固定同一行。`Trace.after_tests` 先借三列编码证明有足够多的求值点，再导出次数上界。`Readout.recover` 在最后一步才把可见特征值数和整个扩张次数等同。]

#pagebreak()

#top[求值点数与负例  /  §3.3][三列编码为什么不能删][TeX 467–486，570–637]

*造表。* 在奇特征中，$T(y^2)$ 的极化是非退化迹配对乘以 2。在至少二维的非退化对角空间中，$a u^2$ 与 $1-b v^2$ 各有 $(p+1)/2$ 个值，交集非空，故可逐次分离出 $s-1$ 个系数为一的方向。最后一坐标置零，其余取 $[0,floor(sqrt(p/s)))$ 中的整数。相异向量的平方差之和严格介于 $0,p$ 之间。设边长为 $b$，则 $p<=4s b^2$，$(4s)^5<=p$，故 $p^2<=b^5$，当 $s>=6$ 时 $p^s<=(b^(s-1))^3$。#good　`Box.frame`、`side_length`、`trace_code` 在更一般的基域上给出三列单射。

== 恢复时可以不用 Stirling 估计

写 $h=abs(H_0)$，$A=[L_0:H_0]$。固定恢复出的任一编码坐标集合 $W$。对 $v in W$，令 $q_v(y)=T_0((y-v)^2)$。取一组基 $b_i$，则每个 $q_v$ 都是下列 $A+2$ 个函数的线性组合
$ 1, quad T_0(y^2), quad T_0(b_i y) quad (1<=i<=A). $
在 $W$ 上，$1-q_v(y)^(h-1)$ 给出单位矩阵的一行。由多项式展开，所有行都在常数函数与上述函数的 $h-1$ 次单项式张成的空间内。因此
$ abs(W)<=1+binom(A+h,h-1)<=2^(A+h). $
三列合起来单射。记 $m_0=h^A$，$w$ 为三列大小的最大值。由 $m_0^3<=abs(X_0)^4$ 和 $abs(X_0)<=w^3$，有 $h^A<=w^4$。若 $h<=2A$，则 $h<=2^12=4096$，与 $h>=p>= B(s')^2$ 矛盾。

#good　`feature_bound`、`separated_card`、`evaluation_input` 同时给出 $h>2A$ 和 $abs(X_0)>2h^floor(A/2)$。若 $s'<A$，则 $s' divides A$ 强制 $s'<=floor(A/2)$。对每个 $i$，次数 $i$ 的元素都是 $Z^(h^i)-Z$ 的根，按次数求和即矛盾。`full_degree` 得 $s'=A$。前 $d'$ 条投影为零，由 `coordinates_inj`、`tail_card` 得 $abs(X_0)<=h^(A-d')<=m_0^(1-xi)$。

#warnbox[*已机验的负例只反驳删减后的命题。*  取 $H_0=bb(F)_3$，$M=Z^4+Z^2+2$。根满足 $x^8=-1$，故不可能有次数一或二的因子，$M$ 不可约。取 $L_0=H_0[x]$，$z=x^4$，则 $z^2=-1$，$z^3=-z$。立方自同构的可见特征值只有 $1,-1$。然而 $M'=Z^3-Z$ 在整个基域上为零，$u=v=0$ 通过所有迹测试，$4>2$。`SmallField.counterexample` 构造了这座 81 元域。原稿已明确给出这个反例及防护条件。]

#code("theorem counterexample :\n    ∃ (K : Type) (_ : Field K) (_ : Algebra F K) (_ : Fintype K) (x z : K),\n      Fintype.card K = 81 ∧ (minpoly F x).natDegree = 4 ∧ z^2 = -1 ∧ z^3 = -z ∧\n      (∀ b : F, algebraMap F K b ≠ x) ∧ Identity F x z 0 0")

#sma[这里 `F = ZMod 3`。负例的目标只列出局部恒等式和次数，未声称它满足三列编码、大特征或稠密输入条件。建立这些条件的入口是 `Readout.arithmetic`。]

#pagebreak()

#top[模型的几何输入  /  §§4.1–4.2][真正要固定的代数几何常数][TeX 639–784]

#paper　*有界语言的作用。* 一个有限长度的环语言公式在代数闭包中求值。消去一个量词时，若所有 $F_i$ 都恒零，只须保证不等式乘积 $G$ 非零。否则，存在共同零点而 $G$ 不消失，等价于 $gcd(F_i) divides.not G^a$，其中 $a>=1$ 至少是各方程的次数。指数 $a$ 覆盖重数，最大公因式为单位时判为假。欧几里得算法有限分支中，先记录首项是否为零，再清分母。每个决定分支的计算均可压成有界域事实。*量词在代数闭包中* 这一点将影响 §5 的根证书。

维数估计须分开处理。构造集投影的高维纤维用分层和维数公式，参见 #link("https://stacks.math.columbia.edu/tag/05F6")[Stacks 05F6]。有限域点数的上界即使系数在扩大域中仍成立。逐次与超曲面相交时，保留已包含的不可约分支，用 Bézout 控制其余次数和。正维分支取一个非常值坐标，按小域的所有值切片，降维再归纳。常数只依赖变量数、方程数与次数。此上界不能提供 §4.3 所需的下界。

== 不变完全交的四项性质

设 $r_0=117$，$V=(bb(P)^2)^k$，$J=10(k+r_0)^2$，$a_Y=4k J$。取 $r_0$ 个多次数均为 $a_Y$ 的循环不变截面，参数空间维数记 $P$。先在特征零工作。

+ *插值与光滑。* 至多 $2k J$ 个轨道点。其余各点的消失线性式乘积取平方，再乘一线性式，次数不超过 $4k J-1$，可指定一点的一阶数据。补足次数时除去补因子的可逆一阶数据，再沿轨道平均。$k$ 为素数，非自由轨道只有对角线，维数 $2<r_0$。自由点的坏一阶条件余维 $r_0+(2k-r_0+1)>2k$。
+ *非空与不可约。* 在全线性系嵌入中用射影维数定理得非空，无穷远部分维数至多 $2k-r_0-1$。由 #link("https://stacks.math.columbia.edu/tag/01XS")[01XS] 与 #link("https://stacks.math.columbia.edu/tag/0BEC")[0BEC]，负幂在次数 $i<2k$ 的上同调消失。Koszul 分解长 $r_0<2k$，故 $H^0(cal(O)_Y)$ 仅有常数，光滑及连通推出不可约。对理想层扭一次，得到 $H^0(cal(I)_Y ⊗ cal(A))$ 恰由给定方程张成。
+ *稳定子和曲线。* 非恒等的逐因子变换不可能等于非平凡循环置换。选 $J$ 对点分属 $2J$ 个轨道，$F(U x)=A F(x)$ 施加 $r_0 J>9k+r_0^2$ 个条件。参数曲线坏集仅耗 $6k$ 个参数。
+ *有限纤维。* 固定投影。线及指定点耗 $2k+ell$ 个参数，$J$ 个补全的参数和条件抵消。若存在正维纤维，忘掉补全至少损失 $J$ 维，坏集维数至多 $P+2k+ell-J<P$。余下 $r_0$ 条线的 $2^(r_0)$ 个仿射图给出一致界 $2^(r_0)(r_0 a_Y)^(r_0)$。

#note[*核查边界*　这是原稿固定簇路线的纸面论证。Lean 在此处改为对同一整系数系统允许不同的共同水平。它单独证明较强的跨水平分离性质，避开固定簇的上同调和 Lang–Weil。两条路线不可逐条互换。]

#pagebreak()

#top[模型供给  /  §4.3][只数仿射点线就能得到一致常数][TeX 786–852]

令 $a=abs(H)$，原稿中 $a=p$。统一记 $m=a^s$，$q=m^k$，$b=s(2k-117)-d$，$M=a^b$，$alpha_s=2-k/(2k-117-d/s)$。先固定 $k$，再选择 $j_0,p_*$，模型中的 $j,p$ 可变化。目标是对所有允许的参数给出同一常数。

== 哪些点和线可用

#paper　把 $K/L$ 的每一对仿射坐标按一组 $L$-基展开。共轭矩阵 $A$ 满足 $A^t A=("Tr"(b_i b_j))$，后者非退化。仅对基元作共轭所得线性换元可逆，系数因循环不变而在 $L$ 中。新仿射簇在代数闭包上同构于前页的仿射开集。维数是 $2k-117$。Lang–Weil 的有界复杂度形式给出
$ m^(2k-117)+O_k(m^(2k-117-1/2))>M, $
因 $d/s>xi>0$。必须对所有线性换元使用同一常数，只随固定维数和次数的版本才合适。任取 $M$ 个点即可。

取斜率 $lambda in K without L$。由 $k$ 为素数，$[L(lambda):L]=k$，迹坐标 $b mapsto ("Tr"(b lambda^i))_(i<k)$ 是双射。截距的 $5+7+(117-11)+(k-117-1)$ 个槽正好为 $k$。不同输入由首个行坐标区别，其余六项不增加选择。线数为
$ U=(q-m)m^(k-118)(a^(s-d)-1), quad M/4<=U<=M. $

== 用有限不等式代替渐近混合估计

#good　`Affine.mixing`。对每条非竖直仿射线 $l$，记 $t_l$ 为已选点中落在该线上的点数。每点过 $q$ 条线，两个相异点至多确定一条。故对所有 $q^2$ 条线求和有
$ sum t_l=q M, quad sum t_l^2<=M^2+q M, quad sum (t_l-M/q)^2<=q M. $
选定任意 $U$ 条直线，用 Cauchy–Schwarz 得 $(I-M U/q)^2<=q M U$。当 $k>=240$，有 $2b-3k s>=(k-236)s>=4$，从而 $16q^3<=M^2<=4M U$，于是
$ e(G)>=I>=M U/(2q)>=M^2/(8q)=M^(alpha_s)/8, quad v(G)<=2M. $

#good　`Inc.incidence_edges` 把关联对单射到无向简单图的边。`Affine.realise` 在任意有限域中，从上列精确点线数和图属于同一模型类的假设推出所需两界。`supply`、`extended` 分别接到原稿与下文扩大类的接口。

#note[*实际供给*　`Level.abundant` 对每个域塔给出至少 $m^(2k-117)$ 个同水平点。`Tower.injective` 保证不同标签确实给出不同的线。`PlaneModel.Abundant.power` 由此给出素数幂模型。无须向最终定理提供 `Realises` 假设。]

#pagebreak()

#top[验收顺序  /  §§1，4.4][子列、全阶数对数极限和常数因子][TeX 156–160，854–878]

记 $f(n)="ex"(n,F)$。下面每一层都要 *先固定同一张图* $F$。假定上一页的模型供给对所有 $j>=J$ 及合法 $p$ 成立，且所有这些模型都无 $F$。由没有孤立点可补点，故有
$ 4p^(b_j)<=n ==> f(n)>=c p^(b_j alpha_(s_j)), quad c>0. $
任何按 $j$ 重新选 $F_j$ 的证明都不能直接代入。另假定原稿全阶数上界 $f(n)<=C n^alpha$。两项均依赖组合部分，以下只比较所需的数论输入。

== 第一级　只要模 $s_j$ 余一的素数无界

固定 $j$。用 `Nat.exists_prime_gt_modEq_one` 逐次越过任意阈值，沿 $n=4p^(b_j)$ 取下界。令 $p$ 趋于无穷得到对数上极限至少 $alpha_(s_j)$，再让 $j$ 趋于无穷。与上界合并，
$ limsup_(n -> oo) (log f(n))/(log n)=alpha. $
#good　`subsequence_at_index`、`limsup_from_blocks`、`no_rational_theta`。若 $f(n)=Theta(n^r)$，则对数极限必为 $r$，故排除任何有理 $r$。这一步已足以排除这张图有有理常数因子指数。它只保障上极限，未给下极限或正首项。

== 第二级　固定模数的素数定理

先给定 $epsilon>0$，再取一个固定的 $j$，使 $alpha_(s_j)>alpha-epsilon/2$。设 $y=(n/4)^(1/b_j)$。固定 $s_j$ 的加权素数定理给出 $(y/2,y]$ 中模 $s_j$ 余一的素数。现在 $4p^(b_j)<=n$ 且 $p^(b_j)>2^(-b_j)n/4$。对所有充分大 $n$，
$ f(n)>=c (2^(-b_j)/4)^(alpha_(s_j)) n^(alpha_(s_j))>=n^(alpha-epsilon). $
依赖 $epsilon$ 的正常数可由严格的幂次差吸收。`Inputs.weak` 给出 `WeakRate` 及 $log f(n)/log n -> alpha$。

#good　在固定的 mathlib 版本中，`WeakPNT.lean` 第 108 行的 `Chebyshev.tendsto_sum_log_prime_modEq_div_atTop` 直接给出所用的加权极限。第 166 行还有计数版 `Nat.isEquivalent_card_prime_modEq`。二者的模数均置于极限之外。

== 第三级　常数因子

固定 $j$ 有正的指数差。若改让 $j$ 随 $n$ 增长，前一段的 $2^(-b_j)$ 又不再有统一正下界。必须同时控制 $|log M-log n|$ 和 $(alpha-alpha_s)log n$。原稿用下一页的变模数短区间达到这一点。

#note[第一级与第二级有各自的独立推导。`Result.limit_explicit` 不调用 `StrongPNT`。`Result.theorem_1_1` 经第 13–15 页的构造取得第三级。三个命题都没有断言 $f(n)/n^alpha$ 收敛到正数。]

#pagebreak()

#top[原稿的解析数论输入  /  §4.4][统一的短区间到底给了什么][TeX 854–878]

#paper　原稿引言和正文的尺度同为 $s asymp sqrt(log n)$。取 $X=log(n/4)$，用最大的 $s_j<=sqrt X$，故 $s^2<=X<36s^2$。原稿用 $sqrt(log n)$，更换自变量只调整常数。令 $b=s(2k-117)-d$，$L=X/b$，$y=exp L$。有 $k s<=b<=2k s$，故 $s<=2k L$，$L asymp_k s$。为求 $Theta$，只需 $L-1/s<log p<=L$。原稿选择的相对宽度 $L^(-2)$ 还要小。

== 一条明确的外部假设

令 $psi(x;s,1)$ 为模 $s$ 余一的 von Mangoldt 加权和。用 #link("https://arxiv.org/html/2511.16452v1")[原稿所引加权形式 (1.1)] 的 $A=3$ 情形。`SW3` 把其中的常数和量词全部写出，`psiAP` 是有限和。常数不需要有效可算。

#code("def SW3 : Prop :=\n  ∃ A c : ℝ, 0 < A ∧ 0 < c ∧ ∀ᶠ L : ℝ in atTop, ∀ q : ℕ, 0 < q → (q:ℝ) ≤ L^3 →\n    |psiAP q (exp L) - exp L / q.totient| ≤ exp L * (A * exp (-(c * √L)))")

#good　`Analytic.proper`、`simplify`。算术级数中的高次素数幂损失不超过全体 $psi(x)-theta(x)<=2 sqrt(x)log x$。乘上 $phi(s)<=s<=L^3$，因任意固定多项式被 $exp(c sqrt L)$ 吸收，最终对所有这些模数都有
$ abs(phi(s)theta(exp L;s,1)-exp L)<= exp L/(16 L^2). $

取 $u=1/L^2$。若 $s<=L^2$，充分大时 $L-u>=L/2$，所以 $s<=(L-u)^3$。两端的相对误差均至多 $u/4$。由
$ 1+u/4 < (1+u)(1-u/4)<=exp(u)(1-u/4) $
可得两个加权和之差严格为正。`prime_short` 因此给出 $exp(L-u)<p<=exp L$，且 $p equiv 1 mod s$。由 $exp(-u)>=1-u$ 得原稿区间。`uniform_of_short` 再转入较宽的对数窗口，`good_window` 同时验证 $p>max(p_*,s^10,B s^2)$。

== 没有依赖阶数的隐性常数

#good　`sharp_loss`。$0<alpha-alpha_s<=1/(xi s^2)$，且 $X-2k<log M<=X$。所以
$ alpha log n-alpha_s log M<=36/xi + alpha log 4 +3k. $
这保证了单个统一的下界常数，随后补孤立点。`Analytic.transfer` 给出 `SW3` 和全套 `Inputs` 蕴涵 `PaperGoal` 的条件定理。

#warnbox[固定版本的 mathlib 中未找到能提供 `SW3` 的结论。原稿的这一引用有明确适用范围，未见数学缺口。若把它换成固定模数的渐近公式，误差和生效阈值都缺乏所需一致性。]

#pagebreak()

#top[替代证明  /  1　改变基域][怎样把同余条件交给扩张次数][增补分析，非原稿宣称]

#note[*结论与代价。* 可以将 §4.4 的 Siegel–Walfisz 换成无同余限制的定量素数定理。先扩充模型类，再按 §§7–11 选中间图 $H$，最后固定一张禁止图 $F$。证明给出相同的指数和全阶数常数因子。没有证明原来选定的那张图避开全部新模型，共同水平方案则另行免去 Lang–Weil 的需求。]

取任意 $r>=1$，令 $a=p^r$，允许满足
$ s divides a-1, quad p>max(p_*, (r s)^10, B (r s)^2) $
的全部模型。把算术基域改为 $H=bb(F)_a$，$L=bb(F)_(a^s)$，$sigma(x)=x^a$，$T=s^(-1)"Tr"_(L/H)$。平面扩张仍取 $K=bb(F)_(m^k)$，$m=a^s$，$tau(y)=y^m$。原来的 $r=1$ 仍允许。这里 $r$ 是模型参数，和后面的大共度指数无关。

== 原证明逐处需要改什么

*特征值与读数。* 循环群判据中将 $p-1$ 改为 $a-1$。对 $lambda in H^*$，有 $lambda^((a^s-1)/(a-1))=lambda^s$。仍有 $s$ 个特征值，非零向量比在 $H$ 中。读数 $f(g^i)=i dot 1$ 仍落在素域中，基数为 $p$ 的下界及整数提升不变。行恒等式对 *全部* $b in H$ 成立。恢复引理本身从一开始就允许不动域严格大于素域。

*三列编码。* 直接照抄原盒子会只给 $s-1$ 个素域坐标，未必容纳 $p^(r s/3)$ 个点。取满射 $S="Tr"_(H slash bb(F)_p)$。在 $r s$ 维素域空间中以 $S ∘ T$ 做盒子。该泛函满射，故 $(u,v) mapsto S(T(u v))$ 非退化。若 $S(T((x-y)^2))!=0$，则 $T((x-y)^2)!=0$。这就得到 $abs(W)^3>=p^(r s)$。#good　`Box.trace_code` 已对域塔及给定次数条件证明这一点。

*几何和图。* §4 以 $m$ 作为几何计数的底，线数和混合估计如第 10 页。§5 只用特征下界与有界复杂度。§6 用 $tau$ 的准确阶 $k$、$sigma$ 的域自同构性质和有界表检验，未见需要 $sigma$ 是绝对 Frobenius 的步骤。§§7–10 读取同一格式的点、线和表，§11 只用射影平面的关联性质。模型选择无上界的 $r$ 不增加测试个数。

#good　`LabBuilder.laboratory_power` 从 `GoodPower` 构造完整的域塔与表，`Level.lower` 作用于同一个模型类。上界在 `Projective.goal` 处只需固定语言和预算，与 $r$ 无关。

#code("theorem laboratory_power (hk : 0<k) (hj : 6≤j)\n    (hp : Aux.GoodPower k p₀ (period k j) r p) :\n    ∃ a : Lab k, CharP a.L p ∧ Fintype.card a.L=(p^r)^period k j ∧\n      a.t.S.card=(p^r)^(period k j-d j)-1")

#pagebreak()

#top[替代证明  /  2　Pell 同余][给所有大素数共用一个较小的次数][独立算术引理]

#good　对每个 $k,l>=1$，取 $j=32l$、$s=C t_j$。存在 *先于素数* 选定的正整数 $r$ 满足
$ r l^3<=phi(C) s, quad forall p, quad gcd(p,s)=1 ==> p^r equiv 1 mod s. $
若直接用 $phi(s)$，缺少因子 $l^3$，不足以保证下一页的素数窗口。

#code("theorem automatic_degree {l k : ℕ} (hl : 0 < l) (hk : 0 < k) :\n    ∃ r : ℕ, 0 < r ∧ r*l^3 ≤ (C k).totient * period k (32*l) ∧\n      ∀ p : ℕ, p.Coprime (period k (32*l)) → p^r ≡ 1 [MOD period k (32*l)]")

== 第一步　一个可验证的乘法阶

Pell 递推给出 $d_(2m)+1=2d_m^2$、$t_(2m)=2t_m d_m$，且 $gcd(2t_m,d_m)=1$。对正偶数 $m$，在环 $bb(Z) slash d_m bb(Z)$ 中取 $z=2d_(m/2)$，于是 $z^2=2$。令
$ u=3+2z, quad v=3-2z, quad u v=1, quad w=u^2. $
递推给出 $u^i+v^i=2d_i$。故 $w^i+1=2d_i u^i$，等于零当且仅当 $d_m divides 2d_i$。第一次出现为 $i=m$，因为 $i<m$ 时 $0<2d_i<d_m$。于是 $w$ 的阶整除 $2m$。若为真因子 $h$，则 $h<=m$，$w^(m-h)=-1$，矛盾。因此 $2m divides phi(d_m)$。此处无须假设 $d_m$ 为素数。

== 第二步　在三次倍增中各省一个因子

用不变量 $l divides R$，$R l^g<=t_n$，并令 $R$ 为所有模 $t_n$ 单位的公共指数。初始取 $n=4l$，$g=0$，$R=phi(t_(4l))$。由于 $d_(2l) divides t_(4l)$，第一步给出 $l divides R$。对下一步令
$ R'=2R phi(d_n)/l, quad n'=2n, quad g'=g+1. $
因 $l divides n$ 且 $n$ 为偶数，$l divides phi(d_n)$。故 $R'$ 是 $2R$ 的倍数，仍被 $l$ 整除。又因 $l divides R$，它也是 $phi(d_n)$ 的倍数。对与 $t_(2n)$ 互素的 $p$，$p^R$ 为奇数且模 $t_n$ 余一，平方后模 $2t_n$ 余一。再用 $d_n$ 与 $2t_n$ 互素，合并同余。最后
$ R' l^(g+1)=2(R l^g) phi(d_n)<=2t_n d_n=t_(2n). $

== 第三步　处理 $C$ 和 $t_j$ 的公因子

倍增三次得到 $R l^3<=t_(32l)$。取 $r=C phi(C) R$。令 $x=p^(R phi(C))$，则 $x$ 同时模 $C$ 和 $t_j$ 余一。$x^C-1=(x-1) sum_(i<C) x^i$，后一因子被 $C$ 整除，故整个乘积被 $C t_j$ 整除。这样不需要对两个模数误用互素假设。

#sma[对应 `PellSplit` 和 `Extension`。`order_twice`、`totient_factor`、`overlap`、`step`、`iterate`、`automatic_degree` 都未调用任何素数分布定理。]

#pagebreak()

#top[替代证明  /  3　全阶数覆盖][现在只需普通的带误差素数定理][独立解析归约]

固定 $k$ 及特征阈值 $p_*$，令 $X=log(n/4)$。取最大 $l$ 满足 $s=s_(32l)<=sqrt X$。由相邻比至多 6，最终有 $l -> oo$ 且 $s^2<=X<6^64 s^2$。以前页的 $r$ 定义
$ B'=r b, quad L=X/B', quad b=s(2k-117)-d. $
有 $b<=2k s$，$r l^3<=phi(C)s$。因此
$ L >= l^3/(2k phi(C)), quad log B'=O_k(l). $
同时 $s<=C 6^(32l)$，故 $log max(p_*,(s r)^10,B(s r)^2)=O_(k,p_*)(l)$。特别地，若能取 $log p in (L-1/B',L]$，就有 $p>s$ 且满足全部特征阈值，进而自动有 $s divides p^r-1$。

== 定量输入只涉及所有素数

#code("def OrdinaryPNT : Prop :=\n  ∃ c : ℝ, 0 < c ∧ ∀ᶠ L : ℝ in atTop,\n    |thetaAP 1 1 (exp L) - exp L| ≤ exp L * exp (-(c * √L))")

#good　`thetaAP 1 1` 与普通 $theta$ 逐点相等。#link("https://github.com/AlexKontorovich/PrimeNumberTheoremAnd/tree/471f10c8164d59ed782680c5cd5d884e632e43c9")[Prime Number Theorem and More] 的 `StrongPNT` 给出 $abs(psi(x)-x)<=C_1 x exp(-c_1 sqrt(log x))$。mathlib 的 `Chebyshev.isBigO_psi_sub_theta_sqrt` 给出 $abs(psi-theta)<=C_2 sqrt x$。

当 $sqrt L>=2c_1$，有 $sqrt(exp L)<=exp(L-c_1 sqrt L)$。又最终 $C_1+C_2<=exp((c_1/2)sqrt L)$。`Aux.ordinary` 由此得到上式，取 $c=c_1/2$。因为 $sqrt L$ 至少按 $l^(3/2)$ 增长，$log B'=O_k(l)$，两端相对误差最终至多 $1/(4B')$。`Aux.windows`、`Aux.choose_power` 比较两个 $theta$ 值，得到所需素数。

== 常数损失

由 $M=p^(r b)$ 得 $X-1<log M<=X$，所以 $4M<=n$，且
$ alpha log n-alpha_s log M <= 6^64/xi + alpha log 4 +3/2. $
#good　`Aux.cover`、`Aux.lower`、`Aux.sharp`、`Aux.from_ordinary`。常数很大，但依赖于已固定的 $k$，不依赖 $l,r,p,n$。该论证保留 $Theta$，没有试图得到首项系数。

#note[最终证明依赖 `StrongPNT` 的 Lean 证明。`FKS28` 和 `SW3` 都有独立的条件推论，均未进入主命题的证明项。]

#pagebreak()

#top[消去公共参数  /  §5.1][有限性要随同见证一起转移][TeX 880–972]

设每次赋值共有一个有界长的代数闭包参数元组，$phi_y=tau(hat(y))$。每个 $y$ 的公式还可用有界多个随 $y$ 选的域名称。关键假设是有界见证同时强制解集有限且 $phi_y$ 属于其中。仅仅在某个赋值中解集碰巧有限没有作用。

== 先选公共的单项式，再逐元素作消元

消量词后，一个在 $phi_y$ 处成立的合取项至少有一条关于自由变量 $Z$ 的非零多项式的消失条件。否则排除有限个点后处处成立。把涉及公共参数的所有有界单项式列出。保留 $B_1=1$，逐一处理下一项。若所有末系数非零的独立性不等式可以一起加入并维持目标一致性，就保留该项。否则，失败批次中至多 $b$ 个旧条件强制至多 $b$ 个相反等式的析取。

#good　`Local.choose_branch` 的精确预算是 $u+m b$，$u$ 为析取见证的成本，$m$ 为候选个数。对每个失败分支各取至多 $b$ 个旧条件，与原见证合并即可证反。固定等式后，另付末系数的非零性、求逆和乘法成本，解出新项。若计算成本为 $u$，按文中取 $b+b(u+2)(b+1)$ 足够。沿有界列表反向确定各步预算。对每个非零系数向量，只需单独保留对应不等式。

== 奇异情形的次数分隔

设保留 $v$ 个单项式。每个 $y$ 的有界列表含非零向量多项式，次数至多 $D_2$。令 $h_i=(D_2+2)^(i-1)$，在 $y^(h_i)$ 的列表各取一行，构成矩阵 $P_i(Z^(h_i))$。检查幂计算后，若这些等式都成立，赋值矩阵消灭首分量为一的列向量。满秩时取行列式。

若首个相关行为 $j$，先选前 $j-1$ 行的非零小行列式 $Delta$。任一 $j$ 阶子式沿末行展开为 $sum_i Z^(h_j i)D_i(Z)$，每个 $D_i$ 的次数至多 $D_2 sum_(a<j) h_a<h_j$。区间互不相交，故所有 $D_i$ 为零。#good　`spaced`、`replace_row` 通过取系数和行列式对一行的线性证明此步。于是任以末行非零系数向量 $w$ 替换后，小行列式仍全零。若赋值后的 $Delta(phi_y)!=0$，则该 $w$ 在前面各行张成空间中，与独立性冲突。

#note[*Lean 的写法*　`Project.formula` 把有界代数描述、有限性和实际命中送入向量方程。取 $h_i=(r+1)^i$，每一位置可放相应的系数行或标准基向量。选一个可逆阵使实际行尽量多。若全是实际行，矩阵将消灭共同的非零向量。余下的一个位置可先用非零系数向量补，再用实际行换回。最大性使后一行列式为零，前者不为零。幂次间隔保证得到的多项式确非零。]

#good　`QE.Visible.exists`、`QE.Visible.finite` 与 `QE.Regular.vectors` 负责消量词和系数检验。`Project.select` 与 `LiftSelect.vector` 在给定任意目标一致性之前先固定次数上界。因而没有用逐个赋值的有限性冒充统一界。

#pagebreak()

#top[固定自同构  /  §5.2][不同元素的像怎样同时确定][TeX 974–1056]

令 $d=D_3$。#good　`common_splitting` 构造一个次数 $d!$ 的扩域 $E/R$、幂基和首一不可约表示。每个次数 $i<=d$ 的不可约因子整除 $Z^(abs(E))-Z$，因为 $i divides d!$。`factorial_split` 由此给出统一分裂。这里分裂的是 $R$ 上真正的多项式。

#paper　赋值中把表示多项式的首项写成字面常数 $1$，取一个根 $omega$，低次代表在此求值。只需对实际使用的有限个等式做模表示多项式约化，对每个非零差检验一个乘法逆元。命名后的多项式可以约化，求值也无需在所有名称上同时单射。每个像的列表 $S_x$ 至多有 $d$ 项。

== 候选对和共同选择

$C_x(B)$ 收集固定该像后仍可满足所有至多 $B$ 项批次的候选。$D_(x,y)(J)$ 则同时固定二像。这里“固定”表示把指定等式加入可抽取的条件集，检验时要把这些等式的占位费也计入。令 $P(x,a)$ 为指定等式，$u$ 支付一次二元线性计算和候选表检查。

+ 以 $J=B_i+u+2$，要求 $B_(i+1)>=1+d J$，则 $C_x(B_(i+1)) subset.eq "pr"_1 D_(x,y)(J)$。若该对可选，用至多 $u$ 个旧条件加两个指定等式把 $(a,c)$ 投影到 $C_(x+t y)(B_i)$ 中的 $a+t c$。这也覆盖 $x=y$。
+ $d+1$ 层的候选数最大值在 $[1,d]$ 内不增。相邻两层取到相同最大值 $m$ 时，在后一层取达到 $m$ 的 $x$。每个 $y$ 的候选对至多 $d^2$ 个。两个不同的对至多排除一个 $t$，特征大于 $d^4$ 时可从 $0,…,d^4$ 中分离所有对。
+ 于是对数至多 $m$，而第一坐标已至少 $m$ 个，每个都有唯一搭档。*全域固定一个* $a in C_x(B_(i+1))$。每个错误搭档各有至多 $J$ 个排除条件，合上列表可逐个加入正确等式。由三项批次检验加、乘，另检验保一。得到 $R$ 到 $E$ 的域嵌入。其像为 $Z^(abs(R))-Z$ 的全部根，因而与指定子域相同。

#code("theorem select_field [CharP E p] (ι : R →+* E) (hp : d^4 < p)\n    (hl : Laws Γ S P d u) (h : Cons Γ (budget d u (max b (u+3)))) :\n    ∃ σ : R ≃+* R, (∀ x, ι (σ x) ∈ S x) ∧\n      Cons (Γ ∪ Set.range (fun x => P x (ι (σ x)))) b")

#good　`Laws` 显式要求上述有限列表及线性、加法、乘法、保一的局部见证。`finite_selection` 证明选择，`select_field` 再得到自同构。预算递推收足 $1+d J$ 和批次替换成本，无须沿用原文的精确数值。`Project.formula` 与 `Project.select` 已从受控的命名计算产生见证。

#pagebreak()

#top[有限纤维与统一试验  /  §§6.1–6.3][为什么试验可以在输入之前固定][TeX 1058–1213]

$|R|=q$，$a=(k-1)/117$ 为整数，$t=2k+1$。从一条富线的参数中至多丢一个无穷远点，余下 $|V_1|>=q^(ell/k-gamma)$。域名称只在一个赋值内运算，先要求参数向量的同一个二阶非零子式。模型的射影变换和共轭给出 $k$ 条带参数的直线，代入 $Y$ 得到集合 $Z$。

== 从正维纤维排除坏参数

#paper　若余下 $b$ 个坐标未固定，§4 的有限纤维性质给出维数至多 $max(0,b-117)$。选择 $a$ 组多项式，系数空间维数 $P=k a t$。设某个固定 $X_0$ 的纤维含曲线，恰有 $b>=1$ 个非常值坐标。曲线上能同时选 $t$ 个点使每个活动坐标的 $t$ 个值互异。先定输入和非活动系数，再对每个活动坐标作 Vandermonde 插值，故关联集维数至多
$ P+k-b+t b-t a min(b,117)<=P+k-b. $
坏参数的纤维至少有 $t$ 维，投影后严格少于 $P$。按有限个活动坐标集取并。有限纤维由 Bézout 控制。消去“存在过多不同解”这一有界公式的量词，坏集无内点，每个非空析取分支内有一条非零多项式等式，故有次数统一的例外多项式。

== 任意给定扰动都用同一组起始系数

对角相交至多 $k a_Y$ 点，固定 $k a_Y+1$ 个相异见证后可选定一个被移动的 $zeta$。$k$ 为素数，故其 $k$ 个共轭互异。扰动网格经 Vandermonde 矩阵及平移后，次数至多 $D_1$ 的非零多项式不能在整个网格为零。这里需特征大于 $D_1$，且 *保留试验表达式的全部下标*，即使在 $R$ 中两个值相同。

#good　可只随机选常数项和一次项。把试验 $t'$ 的所有高次项和扰动记为任意固定函数 $Delta_(t')$，令 $V=R^a$，$U=V_1^a$，$Q(x)=A+x B+Delta_(t')(x)$。$A,B$ 在 $V$ 中均匀取值。两点取值给出 $V^2$ 到自身的双射。设 $N$ 为落在 $U$ 的输入数，$mu=q |U|/|V|$，则方差至多 $mu$。若 $mu>4|T|$，存在同一对 $A,B$，对所有试验都至少有 $mu/2$ 个输入。`Trials.all_trials` 用有限求和证明此结论。

因 $mu>=q^(1/k-a gamma)$ 且 $1/k-a gamma>1/(2k)$，全部常数阈值最终同时满足。现在按有界析取一次固定试验，才取 $Z_0$ 中的点作单项测试。这个顺序同时满足宿主域的输入数和模型端的有限纤维。

#route[*对应的实际证明*　`Fibre.exception` 在正特征阈值之前固定整数参数和例外式的格式。`RichLine.reads` 从真实富线、两个定标点和代价有界的试验得到一个共同自同构。第 42–45 页给出共同水平模型对有限纤维和射影唯一性的额外检验。]

#pagebreak()

#top[从外到内恢复  /  §§6.3–6.5][先定自同构，再定坐标和截距][TeX 1176–1311]

== 外层 $tau_0$ 不能预设是标准 Frobenius

#good　`Trials.powers`。若 $|Z_0|^b>q$，存在同一组 $b$ 个系数 $rho_i$ 使每个 $y in R$ 都可写成 $sum_i rho_i(x_i-x'_i)$，其中各输入来自 $Z_0$。证明按所有系数对碰撞对数双计。两个不同的输入元组碰撞时，选一不同的位置，其余系数唯一决定该位置的系数。取碰撞数不超过平均的系数组，由 Cauchy–Schwarz 得像集大小严格大于 $q/2$，故其差集为全域。取 $b=3k$ 绰绰有余。

对每个 $y$ 只用这 $2b$ 个输入。固定第零坐标后的独立有限补全使 $tau(hat(y))$ 只能有有限多种值。公共参数仅为参数矩阵、试验系数的共轭和 $tau(hat(rho_i))$。§5 先给出一致的 $D_3$，再定 $p_*=max(p_Y,D_1,D_3^4+1,3)$。若恢复域特征不够大，至多 $p_*$ 次加一已矛盾。迭代 $k$ 次得 $tau_0^k=1$，且移动 $zeta$。#good　`outer_size` 在这些前提下给出 $[R:L_0]=k$ 和 $q=m_0^k$，$L_0="Fix"(tau_0)$。

== 射影变换必须由同一组点唯一确定

#paper　删去至多 $q+1$ 个无穷远点后仍有至少 $m_0^(2k-117-k gamma)/2$ 个共轭元组。以多齐次单项式值作行，取至多 $binom(a_Y+2,2)^k$ 个基行。无解可由消量词转移而矛盾，每个解又自动对全部行有效。两个不同的逐因子射影变换将给出 $Y$ 的两个不同逆像，靠的是稳定子平凡。交集维数至少降一，撤去共轭矩阵后只有 $O_k(m_0^(2k-117-1))$ 个元组，与 $k gamma<1$ 冲突。

方程系数在 $R$ 中，唯一的射影解固定于 $q$ 次幂。每个矩阵先归一化一个非零项，才推出代表在 $R$ 上。把“所有解都等于这一元组”的有限公式再转移一次，所有线均使用同一个 $U_0$。线的变换用逆转置。

== 内层 $sigma_0$ 和最终计数

两线检验先固定全局五项，并保证同一输入给同一行。因斜率不在 $L_0$，`slope_degree` 与 `intercept_bijective` 给出迹坐标双射。于是
$ m_0^(2k-117-k gamma)<=|cal(L)|<=m_0^k m_0^(k-118)|X_0|, quad |X_0|>=m_0^(1-k gamma). $
#good　`retrieve` 用 $|X_0|^2>m_0$ 得 $y=(u'-u)/(v-v')$，`transfer4` 计算四个像的商。第二分母由行的单射性保证。每个 $y$ 取四线，所有涉及的中间元素加上固定性条件。两种选择若不一致，用两份见证和一个不等式即矛盾。逐个检查域律，接入第 8 页得 $|cal(L)|<=q^(D/k)$。

#good　`Projective.rigidity` 从同一整系数系统建立 `Project.Rigidity`，`Project.Rigidity.counting` 给出 `Counting`。内层从 `Inner.Test.size` 直接调用 `Readout.arithmetic`。无需假设一个适用于全部名称的全局域嵌入。

#pagebreak()

#top[两张表  /  §§7.1–7.2][同一标架必须服务两种运算][TeX 1313–1470]

== 从实际关联得到方程

用 $A,B,D_*$ 的线性形式作坐标。$v$ 在前两线上而不在 $D_*$ 上，$o$ 在后两线上而不在 $A$ 上，取 $w in A$ 且 $w eq.not v$，便有 $w in.not B$。三个向量的三角形取值表保证这组形式足以区分向量。把 $A,B$ 的形式分别缩放成 $F,G$，使 $C=F+G$，两个缩放因子都非零。第三个形式记为 $H_0$。

$A$ 上取 $X_a=H_0(a)/G(a)$，$B$ 上取 $X_x=H_0(x)/F(x)$。一条观测线同时过两点，其方程可归一为 $H_0-X_x F-X_a G=0$，否则也过 $v$，便与 $B$ 重合。对 $c in C$ 代入得 $X_x=X_a+H_0(c)/F(c)$。对 $c in D_*$ 得 $X_x=-X_a G(c)/F(c)$。后者的 $F(c)=0$ 会使观测线就是 $A$，$G(c)=0$ 则 $c=o$。这包含 $c$ 是无穷远点的情形。全部推导允许模型有未列出的额外关联。

== 从普通宿主取到足够多的观测

#paper　写 $Delta<=N^(1+eta)$。计数路径 $v,A,a,j$ 时三种损失至多
$ 2S_T Delta, quad e(G) Delta T, quad S_T N^(2+2eta)/N^(1-delta/2). $
第三项按不合格的 $a j$ 关联收取。稀疏端点对再损失 $N^(5-7eta)$。固定端点后，固定任一内部顶点至多 $T$ 种补全，三条路径可取内部互异。按 $N^4$ 对端点用凸性，并删掉内部重对，余下 $N^(7-20eta)$ 组。固定前三条标架线与 $v$，删掉重复二元组并分角色，得 $|cal(J)|>=N^(2-29eta)$。

共同标点数至少 $(|cal(J)|h/2)^2/N^2-|cal(J)|Delta$。选出 $D_*$ 后取其右点作 $o$。排除重对和重复右点、每对只取一次，余下 $N^(2-68eta)$。*每一个右点分别均分两类观测*，因此同一条见证线永远不会为两表同时使用。两次取公共右集时，第二次左侧及密度仍有原下界，因为删去的只是右点。

#note[*机验使用的实例*　`Boards.tables` 处理 `CleanHost H k 2 n h G`。两张表共用同一物理标架和右集，真实见证线在两表合起来也是互异的。对留下的轻点对，$T=2$ 保证至多共有一线。其余重对用 $S_2$ 控制。上文为原稿的一般叙述，Lean 的终证只使用这个实例。]

#code("theorem tables (hk : 10^40<k) :\n    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →\n      ∀ (v m : ℕ) (H : SimpleGraph (Fin m)) (G : SimpleGraph (Fin v)),\n      CleanHost H k 2 n h G →\n      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),\n        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧\n        Bounds (Real.sqrt n) (delta k) T")

#pagebreak()

#top[四步游走与闭游走  /  §7.3][局部避重为什么能同时做到][TeX 1378–1393，1454–1523]

== 两轮取公共右集

从一个均匀左点的邻域 $I$ 中计坏的有序对，含对角。共度小于 $rho^2 m/64$ 才记为坏，故 $bb(E) B<=rho^2 n^2/64$。最大化 $|I|-16B/(rho n)$，取值至少 $3rho n/4$。删去多于 $|I|/4$ 个坏伙伴的点，代价 $4B/|I|<=rho n/4$。中间右点可从*原来*的 $I$ 中取，至少一半对两端都好。两次应用的最差参数为
$ m>=N^(1-72eta), quad n>=N^(1-145eta), quad rho>=N^(-73eta). $
于是 $rho^5 m^2 n>=N^(3-654eta)$，吸收常数后取 $3-655eta$。相邻重复颜色必回头，不相邻重复颜色则给定中间右点和一个左点就确定另一个，损失 $O(N^(2+2eta))$。

== 多重边的闭游走要按重数计权

#paper　每个非孤立状态赋 $u_x=sqrt(d_x)$，每个具体的边实例贡献 $(u_x u_y)^(-1)$。设 $A$ 是归一化邻接矩阵，$B_i$ 标边，$P_i$ 标状态。$B_i u<=rho u$ 给出 $sum_i B_i^2u<=rho sum_i B_i u<=s rho u$。同理由 $A P_i u<=rho u$ 得到 $sum_i P_i A^2 P_i u<=s rho u$。对角相似后用行和控制特征值，再用原矩阵的对称性控制算子范数，相似本身无须保范数。

在 $A$ 的正交特征基中按项取绝对值。若 $2a<d$，用权重 $(j-a)/(d-2a)$ 在 $a,d-a$ 之间插值。两端指数均偶，交换两个指标后两端总和相同。$2a=d$ 时直接相等。对状态取 $a=2$ 依赖相邻状态无共同标签，对边取 $a=0$。由 $A^(l-2)$ 半正定，每一对冲突权重至多 $s rho "Tr"(A^(l-2))$。又 $A u=u$，故 $1<="Tr"(A^l)$，用 Hölder 后总坏权重严格小于全部权重。

#good　`Darts.loop` 对有向边的翻转、端点、状态及边的标签逐项提出条件。`Darts.long_enough` 供给长度界。先证一个正权闭游走存在，再证明可避免标签冲突。用于高共度的 `Pairing.paired_walk` 以保留边的来源区分平行边，最终从实际游走恢复顶点单射。

#code("theorem loop [Fintype L] [Fintype M] {s ρ : ℝ} (h : Valid D S) (hr : Rare D S s ρ)\n    (hne : S.Nonempty) (hs : 0 ≤ s) (hp : 0 ≤ ρ) (n : ℕ)\n    (hm : (2*((2*(n+1):ℕ):ℝ)^2*(s*ρ))^(n+1)*(Fintype.card (Vert D S):ℝ)<1) :\n    Loop D S (2*(n+1))")

#sma[这里 `Valid` 管理翻转和端点，`Rare` 给出单个标签的局部比例上界。`Loop` 同时记录长度、首尾和标签条件。对所需的偶长 $2(n+1)$，上式把实数开方条件改写为整数幂条件。]

#pagebreak()

#top[避让与非零  /  §§8.1–8.2][一次选择私有坐标，多次复用][TeX 1525–1673]

== 先固定图，再指定可避让的数量

一个位置的值是 $X_a+d_c$。显式位置有额外观测把它接到 $B$ 上，隐式位置只占用两枚私有顶点。*赋相同的值不识别顶点。* 四种颜色按路径顺序 $0,1,2,3$ 读出一个平移或伸缩
$ x mapsto x+d_1-d_0+d_3-d_2, quad x mapsto x (u_1 u_3)/(u_0 u_2). $
一条辅助边把两个坐标和联系起来。沿 999 条边交替加减，内部状态抵消，常数项保留一次。#good　`Reading.steps`、`Reading.pair`、`Reading.path` 沿实际图的端点定义进行推导。若改成偶长，交错符号之和为零，无法直接推出同一平移。

每个隐式位置恰接一个额外的比值词，终点是新的显式位置。输出非零迫使输入非零，新的终点不引入下一轮测试。图先由列表和固定长度确定，再取 $K_*=10v(H)+100$。#good　`expose_injective` 和 `Reads.nonzero` 包括每条比较链内部新增的位置。

== 反向检查替换引理

#paper　对固定词和可用的有序值对，两次独立选择共有至少 $N^(2-2epsilon)$ 种。给定一个私有坐标就锁定它那一边的观测。碰撞、撞到五个路径指标或四种颜色共排除 $O(N^(1+epsilon))$。保留下来的辅助边，两端共同决定起点。固定状态时，给定边标签的某个位置或另一端的某个坐标，至多一种补全，故剥去低度以后标签分数受控。

若至少 $N^2.1$ 条边不能替换，为每条固定一份坏的禁集，先拿走原边自己的五个路径指标。对索引作三色划分，状态、路径、余下禁集分别用一色。每条边保留概率至少 $3^(-9-K_*)$。剥去度小于 $N^0.08$ 的点，损失至多 $2N^(2+2epsilon+0.08)$。长度 1000 的闭游走删掉一边，余路避开其余禁集靠分色，避开其原有五个指标靠状态分色和边标签互异。*第二步不能遗漏。*

每词至多丢 $N^(2.1-1.9)$ 个值对。余者失败率至多 $(N^1.9+O(N^(1+epsilon)))/N^(2-2epsilon)$，所成功的是“对每个至多 $K_*$ 的额外禁集均存在一条路”。若交换成先给定禁集再谈高概率，就不足以顺次选择路径。

#note[`Transport.host` 的量词先固定全部位置和额外禁色数，再取充分大的宿主。对每个好值对，新的禁集可依赖已选择的路径。每次使用只问一条路径，不把对固定禁集的平均成功率当作可逐次避让性。]

#pagebreak()

#top[比较链  /  §8.3][匹配和共词之间还差一步][TeX 1675–1741]

== 为什么留下的是一个可反复使用的匹配

#paper　删坏词的代价是每个词最多 $N^(1/5)$ 个值对，故每张表总共至多 $N^(4.2+4epsilon)$ 个词与值对的关联。取 $epsilon<=theta<1/300$，$E$ 是 $V_0$ 内至少 $N^(2-theta)$ 个非对角有序对。令 $w(p,q)$ 为可在两处使用的共同词数。两次计数并用 Cauchy–Schwarz，得 $sum_(p,q in E) w(p,q)>=N^(6-10theta)$。

*大项占优。* 若至少一半权重在 $w>=N^(2+4theta)$，固定一对 $p$ 和一个词可得至少 $N^(1-17theta)$ 个同时使用它的伙伴。该词在允许的起点上是部分单射，故这些伙伴已构成匹配。对于任意两个伙伴，允许二者相同，取 $q,p,p,p,q'$。中间自比较的共同词数也不低于阈值，每个已用颜色排除 $O(N^(2+2epsilon))$ 个词，四次可顺次避让。

*其余情形。* 丢掉大项和小于 $N^(2-16theta)$ 的项，两份 $E$ 之间至少有 $N^(4-15theta)$ 条边。第 21 页的四步引理产出大小至少 $N^(2-18theta)$ 的集合，任两点间至少 $N^(6-90theta)$ 条游走。每个位置独立、均匀选共同词。对任何已固定端点 $p$ 及至多 $K_*+16$ 个禁色，
$ sum_(q in N(p)) Pr("词撞禁色") <= O_(K_*)(N^(2+2epsilon)) N^(1+epsilon) / N^(2-16theta) = O_(K_*)(N^(1+19theta)). $

== 相邻两次使用的依赖性

考察两个冲突的链接。选一个只属于其中一条链接的内部位置，例如前两条相邻边可选第二个内点。固定另两个内点和另一链接的词，再对所选位置求和。另一链接的抽样分布不依赖此位置，因为游走按位置计重且没有预加“不相等”条件。即使两个位置取值恰好相同，仍按位置独立选词。固定位置共有至多 $|E|^2$ 种，总坏权重 $O_(K_*)(N^(5+23theta))$，严格小于下界。最后贪心取匹配至少 $N^(1-22theta)$。

#good　`Matching.host` 允许四段比较出现相同中点，甚至反复使用同一关系。固定中点后，后半条链仍可避开前半条消耗掉的全部颜色。得到匹配的用途是从任意两个保留元素和任意合预算禁集取出一条有效比较。

#code("theorem host (hk : 10^40 < k) (D : Specs d A X) (t : Wire.Forest X J P L) (K : ℕ) :\n    ∀ᶠ n : ℕ in atTop, ∀ h : ℝ, (n:ℝ)^minPower k ≤ h →\n      ∀ (v : ℕ) (G : SimpleGraph (Fin v)) (Z : Type*) [Fintype Z] (H : SimpleGraph Z),\n      H.Connected → CleanHost (Core.numbered H) k 2 n h G →\n      H.Free (Inc.graph G.Adj) ∧\n      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q),\n        Ranges (Real.sqrt n) (eta k) (delta k) s q ∧ Data s G q ∧\n        Prepared D t T K (Real.sqrt n) (delta k) ∧\n        Complete (Wire.comparable (alphabet T K (Real.sqrt n) (starts T K (Real.sqrt n))) K)\n          (Real.sqrt n)")

#pagebreak()

#top[全标签  /  §§9.1–9.2][比较只需要单向蕴涵][TeX 1742–1801]

== 给每个值对分配代表，包括对角

#paper　比值表取 $theta=3epsilon$ 的匹配。每个点至多出现在两个有序对，取彼此端点完全分离的子匹配足够得到 $ceil(N^(1-70epsilon))$ 项，记为 $T_*:A_* arrow.r V_0$。删除其所有端点后，在差值表分解 $V_1 times A_*$，取 $theta=80epsilon$。出度 $d_x$ 的二阶阶乘和至少 $N^(3-150epsilon)$，除以匹配数的平方 $N^(2+4000epsilon)$，可取同域 $S$ 的两支 $U_0,U_1$。匹配无公共有序对，故对每个 $x in S$ 有 $U_0(x) eq.not U_1(x)$。

按 $theta=10^4epsilon$ 再分解两张表，未覆盖对数至多 $N^(2-10000epsilon)$ 加对角，仍是 $o(|S|^2)$。把 $Q$ 的缺失对分别按 $(x,y) mapsto (U_i(x),T_*(U_i(y)))$ 拉回，单射性确保误差不增。对这四种缺失同时删行，留下 $W$，每行每种缺失至多 $|S|/100$。

#good　`Labels.labels`。对部分标记 $kappa$，把 $(x,y)$ 送到集合
$ B(x,y) = {(kappa(x,z),kappa(y,z)):z in W,"两者均有定义"}. $
缺失率不超过 $1/4$ 就有 $|B(x,y)|>=|W|/2$。理由是对固定的 $x$，第一项确定 $z$。取极大两两不交族，用交叠的代表标记每一对。若部分标记数为 $C$，全标记数至多 $2C^2/|W|$。这一步不需要给部分标记增加对角值，也不要求“有交”是等价关系。

== 同标签怎样转成图上的约束

选取共同的 $(r,s)$。对第一个有序对分别接两条比较链，给出 $z-x=z'-r$ 与 $z-y=z'-s$，故 $y-x=s-r$。在比值表得到 $z/x=z'/r$ 与 $z/y=z'/s$，消去 $z$ 后得到 $y/x=s/r$。再用新的一组中间位置处理第二对。总计四条链。#good　`compare_ratios` 显式要求 $z eq.not 0$，并检查四个分母。

#note[*只承诺同标签可比较。*  两个真正相同的域差或比值可以有不同标签。§10 的压缩只用同标签推出等值。主文第 1979–1981 行同时反转两对次序，减法改号、比值取倒数，均合法。]

#route[`Routing.host` 把差与比值的路线接入同一个宿主。`Compare.from_host` 再由单向蕴涵做线性压缩。只有同标签时才宣称模型中的数值相等。它们的逆命题没有进入最终证明。]

#pagebreak()

#top[一个跳变  /  §§9.3–9.4][模型里会出现同一个检验][TeX 1803–1864]

== 把量词写在所有断言的外面

设列表有 $a>=1$ 项，断言由类型 `A` 编号，右变量由 `X` 编号。`Specs.test` 指定所属检验，`arg` 的四个位置允许映到重复变量。列表固定后，每项加一个新变量及恒真断言。不重新判断加入以后是否可行。所有位置、词、共享和分离都只由这份语法决定。

对一个参数出现，差值链给出 $P=x+s-h,R=y+s-h$ 和相应带撇的两式。由两条比值链 $B_1/R=B'_1/R'$、$B_1/P=B'_1/P'$，交叉相乘并用 $B_1 eq.not 0$ 消去，得到
$ 0=P R'-P' R=(s'-s)(x-y). $
#good　`gate_product`。首尾右点不同，$s_0 eq.not s_a$，至少有一个相邻跳变。*先固定这个跳变，再对其所属检验的全部参数使用同一等式。* 允许其他位置也跳变。每条断言四条代表链加四组六条选择链，共 28 条。每链四个词，每词用两次。每个隐式位置另有一个只用一次的比值词。

#warnbox[*删减假设的负对照*　令 $(h,s,s',x,y)=(1,2,3,4,5)$，$P,P',R,R'=5,6,6,7$，令 $B_1=B'_1=0$。四个分母都非零，两条比值等式都成立，但有跳变且 $x eq.not y$。`zero_output_counterexample` 已机验。原稿用非零检验排除了这种赋值。]

== 从实际子图嵌入到原来的检验

#good　`Wire.free`。给定带归属数据的 `Family`，取任一三维域上点线代表，要求点和线各自在比例意义下单射，所有给出的关联都使形式取零。`connected` 和 `Inc.split` 迫使普通图的一份保边单射在整个连通分量上统一选向。对偶用双对偶的评价映射。`Lift.chart`、`Aligned.reading` 从关联推出第 20 页的归一化，`Lift.some_test` 读出同一项全部断言。最后限制到 `keepPt` 和 `keepLn`，保留该项的框架、非哑变量、树和原关联，去掉哑变量与新增线路。

#good　`Catalog.rejected` 由标架两种定向的读出得到模型避图。清单包含每个预算内在正反两向都不允许的检验的相应命名形式。`Catalog.applies` 处理换名。具体列表由模型类和预算固定，大小可以很大，仍在宿主阶数之前确定。

#route[*有限性的确切含义*　断言、变量、叶、点根和线根分别用至多 $m$ 个编号，取全部不满足 `Catalog.Pass` 的标准检验。同构重复不影响有限性。条件由集合定义给出，无须决定对所有有限域的可满足性。三个相异变量的 $X_y-X_x=X_z-X_x$ 在两种方向均失败，保证列表非空。]

#code("theorem rejected (h : M∈C) (m : ℕ) :\n    (∀ i, ¬ Wire.Feasible (book C m) (onLine M.r) M.r i) ∧\n    (∀ i, ¬ Wire.Feasible (book C m) (fun j x => onLine M.r x j) M.r.dual i)")

#pagebreak()

#top[宿主实现  /  §9.4][构造整张图时的占用次序][TeX 1866–1923]

== 从指定的第 $i_*$ 项开始

1. 先放所有树和右变量，变量命名互异。树根若也是表中观测的见证线，预留该观测首坐标供后续避让。由于两表见证全局互异，每条线根至多收取一个首坐标。另预留锚点。
2. 用单射性选 $h$ 使 $h,U_0(h),U_1(h)$ 三者不与已占顶点相交。按 $i<i_*$ 或 $i>=i_*$ 置 $s_i=U_0(h)$ 或 $U_1(h)$。激活项的每个参数赋其变量值。未激活项的每条断言只选一个公共值 $y$，使相应四个 $Q$ 对有部分标记，排除至多 $4|S|/100$ 个候选。此时最后一条比值链是自比较。#good　`inactive_four`、`activate`、`compile`。
3. 比较链的每一链接内共用四种颜色，跨链接避让。只有显式位置占一个右顶点。给每个隐式位置另选一个新右点和一个可用词。中间值允许重复。
4. 各位置独立选择私有坐标，每个位置只选一次。不同使用可以共享一个位置，各自用到的两个位置却由 `distinct_uses` 保证不同。若一个值有 $d$ 种选择，撞到已占集 $S'$ 的选择数至多 $2|S'|$，撞到另一私有位置的概率至多 $4/d$。用词的坏事件只涉及该用词的两个端点。
5. #good　`Sample.realize` 把上一步和对所有禁集均可补路的假设接合。它在有限乘积上交换两个指定坐标以作双计，按事件个数加一的倒数限定每项概率，再用并界。各次补路可自适应地避让已经放入的顶点。每次内部新点数恰为 $2 dot 998+5 dot 999$，不含两端的四个坐标和词的四种颜色。
6. #good　`triple_injective` 逐类证明两叶观测、显式观测、坐标观测及四步词观测没有相同的有序三元组。`Table.reserve`、`Placed.copy` 用真实见证线，连同树和标架给出全局保边单射。无需检查非边。

#good　`Wire.assemble` 把六步接到同一张 `H D t` 上。输入 `Seed` 包含已放好的树、互异变量和上述三个开关点。`Routes` 给出可比较关系，`Offers` 限定单次用词、私有观测数和单对失败界。`enough` 要求非零测试可选到一个新终点及四种新色，终点只需在大集合 $V$ 中。总预算用 $2v(H)<=K_*$ 即够。

#note[*实际嵌入*　`Plant.host` 在已经放好的整片树上完成所有线路和保边单射。`ForestFill.host` 用一项检验的旧数据补齐其余树，再调用它。这一步与第 25 页的模型排除方向共同构成单图转换。]

#code("theorem host (hk : 10^40 < k) (B : Wire.Family D t) :\n    ∀ᶠ m : ℕ in atTop, ∀ h : ℝ, (m:ℝ)^minPower k ≤ h →\n      ∀ (v : ℕ) (G : SimpleGraph (Fin v)),\n      CleanHost (Core.numbered (Wire.H D t)) k 2 m h G →\n      ∃ (s : UnitScale) (q : ℕ) (T : Tables s G q)\n        (p : Plan (Routing.comp T (Plant.allowance n A X E P L) (Real.sqrt m)) (Real.sqrt m)),\n        Ranges (Real.sqrt m) (eta k) (delta k) s q ∧ Data s G q ∧\n        Prepared D t T (Plant.allowance n A X E P L) (Real.sqrt m) (delta k) ∧ Session B p h")

#pagebreak()

#top[复用已知比较  /  §§10.1–10.2][锚点可以换，原变量不能混同][TeX 1925–2050]

== 两次挑锚点没有循环

对任意 $W' subset.eq W$、$|W'|>=N^0.999$，同颜色的两条不同观测给叶的主线与陪线。设符合右点限制的观测数为 $M$。固定第二条的首点 $a_0$ 后有至少
$ (M^2/N^(1+epsilon)-M)/N^(1+epsilon)>=N^1.99 $
枚叶。主线唯一确定陪线，因首点是 $a_0$ 而主线首点不同，主线集合与陪线集合分离。每条主线排除四条标架线及与 $a,b,c$ 构成重对的邻点，至多损失 $4T+3N^(1-delta/2)=o(h)$。按 $N^0.4$ 两次截断，落在小度点的关联各损失至多 $N^2.4$，得到 $|cal(P)_1|,|cal(L)_2|>=N^1.97$。

固定 $P in cal(P)_1$。禁用任一 $a,b,c$，因与 $P$ 非重，损失小于 $T$ 条候选。禁用 $b'$ 或陪线则先由 $a_0$ 确定 $c$。先选线根，再取不同的中间点和点根，最后选叶，可同时避开一切固定数量的原有顶点。第一次取 $W'=W$，把`assemble`的逆否命题应用于不可行检验，得到所有有界批次的基本比较。第二次改为 $W'=V_*$，旧比较既不引用锚点，也不引用原树。重新取标架中的锚点不会改变这些比较。

== 压缩总成本

对 $j$ 个有号差，逐项有至少 $w/(2Lambda)$ 个代表。连接相邻端点的 $j+1$ 元标签组和指定的原表达式唯一决定整条链，所以有至少 $(w/(2Lambda))^j$ 个不同组。极大不交族给至多 $Lambda (2Lambda^2)^j w$ 个标签，两表达式碰撞需要 $2(3j+1)$ 次比较。事先固定符号模式和项数，不能无条件比较不同模式的标签。

对 $b in V_*$，比值标签提供至少 $w/(16Lambda)$ 对 $g_b X_u=X_(pi_b(u))$。两次这样的比值与一次差比较给出
$ g_b X_z=g_b X_t + X_(pi_b(u))-X_(pi_b(w')). $
对二次单项式先提一次，再对两个变化项各提一次。十二项最多 36 个代表、48 个有号项。标签倍数 $H_* = 2^192 Lambda^169$，证书成本 $2 dot 36 dot 3+2(3 dot 48+1)=506$。

#good　`ForestFill.extend_test` 保留指定测试的根、叶和变量，补足其余森林。`Compare.from_host` 对一批压缩等式同时提供见证。一个基本比较至多占四个右变量，打包预算还须计入粘合时的公共位置。

#pagebreak()

#top[符号域  /  §10.3][从局部等值决定得到一个有限域][TeX 2051–2099]

== 一个碰撞同时需要哪些非零事实

#paper　符号是 $(X_i-X_j)/(X_l-X_t)$，$i,j,l,t in V_*$ 且 $l eq.not t$。每个测试都带上 $h_*$ 和涉及的右点。两个符号做加减乘法后写作 $P_1/P_0$，分子最多八项、分母最多四项，分母是已知非零差的积。上页的标签界适用于 *固定* 的 $P_0,P_1$。由于 $|V_*|>=w/(16Lambda)$ 且 $H_* Lambda^2$ 的增长指数小于 $1-5000epsilon$，有 $|V_*|^2>2H_*w$。

取 $P_0 X_a+P_1 X_b$ 的两个不同输入发生标签碰撞。若 $b=b'$，同一可行测试会迫使 $a=a'$，与输入不同矛盾。故得到有证书的等式
$ P_1/P_0=(X_(a')-X_a)/(X_b-X_(b')). $
应用于两个符号之差，$a=a'$ 给等号，$a eq.not a'$ 给不等号。选择等值决定时，若换一对碰撞给出相反结果，将两份计算放在一个检验就矛盾。这里没有要求整个域在某一个模型中实现。

== 建议的 Lean 实现顺序

1. 在固定有限四元组类型上定义 `Decision`，并要求一个有界比较批次能强迫决定的正值或负值。用一个检验同时验证自反、对称和传递性，至多三份决定。生成 `Setoid` 和 `Quotient`。
2. 对每个运算选出一份归约。合并输入等值的两份决定、两份运算归约及一份相反的输出决定，证明与代表选择无关。逆元先判断非零，再交换差，零的逆另取零。逐条用同批实现核查域律。原始四元组转换为指定代表时也须附上等值决定。
3. 固定分母和一个分子指标，改变另一个指标得到 $q>=|V_*|$。每一类至少有 $|V_*|^4/(2H_*w)$ 个有序不同输入碰撞。同一 $(a',a,b,b')$ 若计于两类，把两份归约和类不等决定合并就矛盾。故 $q<=2H_*w$。

#good　`Symbols.region` 把等值决定、五类域事实、域的大小和重选锚点送入同一次有限构造。商集上的运算不依赖所选代表。`Certificate.read` 直接使用其输出。没有把一个模型里的全局相容性作为前提。

#code("theorem region (hp : Platform C m p h) (hm : 40000≤m) :\n    ∃ V, Nonempty (Region C m p h V)")

#pagebreak()

#top[局部证书  /  §§10.4–10.5][同根比较和异根比较必须分开][TeX 2101–2199]

== 坐标的共同来源

写 $Delta=X_(j_1)-X_(j_0) eq.not 0$。把 $A,B$ 两条线上的原点分别移到 $a_0,j_0$ 并统一横向尺度后，叶主线由
$ [(X_b-X_(b'))/Delta:0:1], quad [(X_b-X_(j_0))/Delta:1:0] $
的连线给出。两分数都是原始符号。同一批次中所有叶必须共用 $j_0,j_1$，并记下每个分数到选定代表的等值决定。相交、连线以叉积计算，除以一个非零分量归一化，两对象不同用一个非零二阶子式作证。每一步既要域运算，也要把相关非零决定带到同一可行测试。

*点根* 用两枚新叶的主线交点。*线根* 用两个不同邻点的连线，每个邻点又有两枚叶，且根线不充作叶线。若所交或所连对象在 $R$ 中相同，联合计算会使模型中互异的顶点合一。

#good　`Fresh.independent` 将同根的两份互不重叠证书并入一棵允许的树。若有重叠，取第三份同时避开两者，分别比较。`roots_injective` 对不同根使用两份不相交证书的同一次实现。`incident` 把指定点作为线证书的中间点，避免让两棵独立树共享顶点。三条定理分别保留了新鲜性、树合并和共同计算的前提。

== 方向与测试预算

对每批至多 $2b_0$ 条条件，每个不同根只取一份证书，除标架外共同避让。每个根至多四个中间点、每个点至多四枚叶已覆盖同根合并。每次碰撞最多 506 项基本比较，单条域事实至多一次归约和一次等值决定。总用量 $O(1+b_0)$，在取列表前选定上限。`Local.orient` 证明对大小 $b_0$ 的所有批次有同一方向可行，否则拼接两份相反方向的失败批次就矛盾。允许各批次的矩阵不同，单批内部必须共用点变换与线的逆转置。

#paper　$|cal(S)|>=N^1.98$，$q<=N^1.001$，第一次混合误差至多 $N^0.5105$，第二次至多 $N^0.5155$，均是 $o(h)$。得到两侧至少 $h q/2$ 个对象。换向时两侧都有度至少 $h/2$ 的顶点，仍有富线。实际的尺度、富线与两种方向由 `GeoMix.plane` 和 `Certificate.read` 合并。

#code("def allowance (b : ℕ) := 2000000*(2*b+1)\n\ntheorem read (C : Set Model) (hm : allowance b≤m) :\n    Catalog.Read C m (records C b)")

#note[若两份线证书共用了中间点，先对中间点取并，再为每个不同中间点取一次点证书。同根合并保留了统一的归一化和预算。若两份证书有其他重叠，则选第三份新证书分别比较。]

#sma[每片点证书的两枚叶共有至多 12 个占用条目，绕过两份至多避开 24 个。令 $B=2b$，联合检验至多用 $3B+4$ 份点证书、$B+2$ 个线根与 $400000(B+1)$ 个基本比较。计入每次比较至多四个变量、叶端及公共参照后仍在上式的界内。]

#pagebreak()

#top[三端点共线  /  §11.1][一个线性证明同时处理两种标架][TeX 2210–2273]

原稿分基线共点与不共点，分别用交错和与交错积。两种证明均使用每个点落在一条完整横截线上的事实。下面是独立的简化，可替换该分支。设 $L=2k>=4$，以非零线性形式 $A,B,C$ 表示三条基线。

== 一条横截线给两行相同的系数

横截线含三枚互异点，分别来自三条基线。一点若还在别的基线上，横截线会与该基线共有两点，违反线的单射性。缺失的那条横截线不用来作此论证。$x_0,x_(L-1)$ 各有一条其余横截线，$z_L$ 还有完整的 $y$ 行横截线。令 $D_i$ 为不经过 $x_i,y_i$ 的那条水平基线的形式，即偶数时 $B$、奇数时 $A$。取向量代表并归一化
$ X_i=x_i/D_i(x_i), quad Y_i=y_i/D_i(y_i). $
保持 $z_i$ 的任一非零代表。当对应横截线存在时，
$ z_i = D_(i-1)(z_i) X_(i-1) + D_i(z_i) X_i. $
这是因为两个不成比例的点张成横截线的二维核，用 $A,B$ 读出两个系数，二者都非零。$Y$ 行有相同系数，且对每个 $i$ 成立。

== 一次对齐后沿链传播

取 $T=(X_0-Y_0)/C(Y_0)$，作线性映射 $Phi(t)=t+C(t) T$。它逐点固定 $C$ 的核，把 $Y_0$ 送至 $X_0$。将其作用于 $Y$ 行第 $i$ 条关系，若 $Phi(Y_(i-1))=X_(i-1)$，减去 $X$ 行第 $i$ 条关系并消去 $D_i(z_i) eq.not 0$ 就有 $Phi(Y_i)=X_i$。从 $1$ 归纳至 $L-1$ 后，再作用于 $Y$ 行第 $L$ 条关系，得到 $z_L$ 落在 $x_(L-1),x_0$ 的张成中。完成。无需证明 $Phi$ 可逆。

#good　`PG.transversal`、`PG.advance`、`PG.close` 和 `R0.Real.collinear` 对任意特征机验了上述推导。代码以 $m=L-1$ 为参数，`Pt.z i` 指文中的 $z_(i+1)$。`R0.Real` 只提供三维、长度和指定关联，互异性由比例代表的单射性给出。

#route[在 `R0` 部分只使用射影关联和指定的相异性。线性计算先迫使三个端点共线，再由 `Glue` 部分将该结论用于每一条实际需要恢复的边。极值宿主本身没有射影平面结构。]

#pagebreak()

#top[从 $H$ 到 $F$  /  §§11.1–11.2][哪一步真正需要模型含有全部关联][TeX 2275–2304]

== 一个图，两层拼接

#good　`R0.linear` 和 `R0.tagged` 对所有偶数 $L>=4$ 验证两线至多共有一点及没有一条线包含两个端点。前一条中要排除长度二的循环，后一条用到了最后一条 $x$ 横截线确已删掉。$y_0,y_1,y_2$、最前两条 $y$ 横截线和 $A$ 给出六圈。

把三份 $R_0$ 的后两个端点都接到同一对新点 $u,w$，第一个端点分别为 $P,Q,S$，得 $R_1$。每份均给出 $w=a_i P_i+b_i u$，其中 $P_i=P,Q,S$，$a_i eq.not 0$。不同的 $P_i$ 迫使 $b_i$ 两两不同，否则两点成比例。消去 $u,w$ 得三点共线。`triple_forces` 包含这一消元。

删除 $H$ 全部边。给每一条旧线 $j$ 两个专用新点 $x_j,y_j$，只保留这两个点与 $j$ 的关联。每条旧边 $P j$ 贴一份 $R_1(P,x_j,y_j)$。同一旧线上的边确实重复使用这对点。不同副本仅能在旧点上相交，且每条内线最多有一个旧点，故不产生四圈。原边端点之间仍有路径，所有新顶点也通向旧图。`Glue.linear`、`final_conn`、`Wire.shape` 给出最终图的全部形状条件。

== 模型中推回原图，在一般宿主中向前扩张

若完整模型含 $F$，则每个 $P$ 位于 $x_j,y_j$ 确定的直线，即旧线 $j$。原有点、线已是互异顶点，所缺的只是边。这时必须用模型保留所有选定点线间的关联，才能恢复 $H$。#good　`Wire.forces_H` 和 `Wire.avoids_F` 用 `J x j ↔ onLine r x j` 完成两种方向的推回。前面的 `Wire.free` 只需单向含意。

在普通宿主中，知道三个点在同一条线附近不能凭几何关系补边。此处改用“可扩张性”逐份放置构件。先放旧顶点和每条线的两个新邻点，后续每条旧边用不同内部顶点实现 $R_1$。取 $b=10v(F),T=100b$，可扩张性容许的禁集大小分别是 $R_0$ 的 $4b$ 和 $R_1$ 的 $b$。

== 阈值的改写

#good　`Mass.Law.draw` 给出所有固定 $T>=2$ 的抽样清理，因此实际走 `Wire.after_two`。其中 $T$ 控制清理后允许的共度，$b$ 控制给定嵌入时对旧点的避让。两种参数用途不同。通过第二阈值的完整表构造，最终不要求在每个更大的 $T$ 下另造两张表。

#sma[`Mass.proposition` 另给出对任意有边、有限、连通二部图的清理命题。它是便利接口，主定理在具体关联图上直接调用专用的 `Mass.Law.upper_two`。]

#pagebreak()

#top[常数与抽样  /  §§11.3–11.4][哪些量可以随反例序列变化][TeX 2305–2384]

== 主定理与反证序列有不同的量词

先对固定 $F$ 证明三阶矩界 $C_F$ 存在，再在否定清理命题时取 $k_i arrow.r infinity$。对每个 $i$，从失败命题得到一个固定 $H_i$，以及任意大阶数的坏例，$F_i,b_i,L_i,T_i,C_i$ 都已固定。于是可取
$ log N_i>=i(1+b_i+L_i+log(C_i+2)). $
这只用于清理命题的反证，不能用来把单个禁止图偷偷换成随 $n$ 变化的一列图。$2^(O(b_i))$、$L_i$、$C_i$ 均为 $N_i^(o(1))$。若状态数 $M<=N_i^C$，则 $M^(2/L_i)<=N_i^(2C/L_i)$，此处还用到 $L_i arrow.r infinity$。

二进分组只有 $N^(o(1))$ 类，单类保住的是指数。若需再最大化一个指数，可将有界向量的有限集取 Hausdorff 收敛子列，在第一指数保真的闭切片上取最大。超出最大值一个固定正量的所有类必合计损失固定幂次，否则可再抽出第一指数保真的极限点。慢慢减小阈值可得相对 $o(1)$ 的总代价。#good　`Boundary.slow` 验证了慢阈值的对角选取，前提是每个固定正阈值下已对所需对象统一成立。

== 抽样给出共同的两个新端点

*抽三对。* $|S|=N^(a+o(1))$，密度至少 $N^(-theta-o(1))$，$a>3theta>=0$。独立抽三对，公共邻点期望至少 $N^(a-3theta-o(1))$。若某三元组的共同候选没有 $10b$ 个端点不交的对，极大匹配的端点覆盖所有候选。每个点在全部对中只占 $N^(-a+o(1))$，故这类存活坏三元组期望至多 $N^(o(1))$。最大化“公共邻点数减坏三元组数”再各删一点即可。

*抽邻点。* 条件失败概率超过 $1/4$ 的第一点总质量至多 $4epsilon$。对三个保留点用同一对独立样本，联合失败率至多 $3/4$，避让额外 $b$ 个点再损失 $o(1)$。若在 $W$ 个互异关联、至多 $W/2$ 条线上的失败率小于 $1/16$，至少 $3W/4$ 个关联可用。剔除 $O(b)$ 个旧点、旧线后仍超过 $W/2$，故某条新线上有两个新点，可反复预留直至嵌入 $F$。

#good　`Glue.common_pair` 和 `Glue.sample` 处理三点共用抽样、原子上界与旧点避让。`Pairs.rule`、`Pairs.rectangle_atoms` 另给出有限抽取工具。反例序列的量词在 `Mass.eventually_law` 中闭合。

#route[*对常数的检验*　`Mass.realize` 先在每个 $k_i$ 上固定图和三阶矩常数，再取足够大的 $N_i$，使 $2 k_i$、$4 b_i+2$、$(8^(4b_i+7))^2$ 和局部矩常数均至多 $N_i^(eta(k_i))$。着色成本因此也在反例序列上可吸收。`Mass.eventually_law` 最后消去这条序列。]

#pagebreak()

#top[三阶矩  /  §11.5][先固定 $F$ 取极限，才有统一常数][TeX 2385–2446]

写 $D_3=sum_v d(v)^3$，$k(U)$ 为三个互异点的共度，$V$ 表示三个互异的线。$T_3$ 计两个有序三元组形成的 $K_(3,3)$。按任一侧先选，均得 $T_3=sum_U (k(U))_3=sum_V (k(V))_3$。两侧一次矩之和至多 $D_3$。若 $D_3=0$ 无需处理。

== 反设 $T_3/D_3$ 无界

取 $q=(T_3/D_3)^(1/4)$。任一侧共度小于 $q$ 的贡献至多 $q^2D_3=o(T_3)$。由 $a^3<=5((a)_3+a)$ 及 Cauchy–Schwarz，
$ sum_U k(U)^2<=sqrt(5D_3(T_3+D_3))=o(T_3). $
若正比例的副本的 $U$ 不可扩张，剔除 $V$ 碰到其禁集者至多 $12b sum_U k(U)^2$。六点全红且禁集全蓝的保留概率至少 $2^(-6-4b)$，对当前固定 $F$ 是正常数。按 $(k(V))_3$ 加权平均，固定一个 $V$，其 $t>=q$ 个公共邻点中有 $Omega_F(t^3)$ 个保留三元组。

分三种角色后，用每个后两坐标对的第一坐标数 $a$ 计 $sum binom(a,L)$，固定第一组 $L$ 点，再对后两组重复，得到不交的 $X times Y times Z$，每组恰 $L$ 点。把 $X,Y$ 分别填两行的偶位和奇位，$Z$ 填第三条线。缺失横截线的三个端点按预定次序放置。所有点及基线均红，每个需要的横截线有 $q$ 种以上选择，可避开缺失三元组的禁集和其余已用线，矛盾。这里必须有 $q arrow.r infinity$ 且 $F$ 固定。

== 从有序三元组回到有序对

不可扩张者只占 $o(T_3)$，再平均得某个 $V$ 的邻点中几乎所有三元组均可扩张且共度至少 $q$。上页抽样给足够多 $R_1$ 可用点。每次找一个全新高共度三元组即可预留两点一线，因 $q$ 趋于无穷。故 $T_3=O_F(D_3)$。两点的三阶下降阶乘和等于对侧三元组的二阶下降阶乘和。补上低阶项得两点界。对任一子图重新应用，常数仍为同一 $C_F$。

#good　`cubic`、`moment13`、`moment23`、`cost_blocked` 为有限算术步骤。`Cubic.degree_moment` 从实际图和禁止嵌入得到所需界，`Cubic.local_pairs` 对任意局部子表分别控制两侧。每次限制以后可重新调用，常数仍由原始固定数据确定。

#route[反证中的局部表可以是经过多轮删点删边后的表。估计一个三元组能否扩张时，仍回到原来那张禁止图自由的宿主选取见证。这保证了限制子表时不必重新取得一列不同的扩张常数。]

#pagebreak()

#top[配对的通用步骤  /  §§11.6–11.7][配对成功后，如何避开原来的阻挡集][TeX 2448–2554]

== 先分色，再配对，最后删一个见证

步骤 $(x,y,z,j)$ 含三个基线上的角色点和过三点的见证。两步骤共用 $z$，形成从 $(x,x')$ 到 $(y,y')$ 的边。禁用 $x=x'$、$y=y'$ 及 $j=j'$。多重边按来源计重，边标签是 $z,j,j'$，状态标签是两枚坐标。若线见证延后挑选，则只标 $z$。固定基线和其他参数各自建分量，游走不能中途换参数。

不可扩张的阻挡集不含端点。若之后会置换三种角色，须预先令六个次序都失败，并取六份阻挡集的并。先排除阻挡集内的基线。保留基线、三点及已选见证全红、阻挡集除该见证外全蓝的步骤，并将点和线的不同角色分开。颜色条件相容，损失至多 $2^(O(b))$。闭游走按第一侧开始，最后一条边删掉第一份见证。它是唯一可能落入阻挡集的红点，标签互异使它不再出现。延后选线时，先让阻挡集全蓝，取线时额外回避这一份阻挡集。

每侧删去当前度低于 $E_0/(10M_i)$ 或低于*初始度*十分之一的状态。分别按状态数与初始度之和收取，单侧总损失至多 $E_0/5$，之前的 $o(E_0)$ 删除单列。剩余图既能用平均度界，也能继承相对原度的比例界。固定正幂的节省才够使用长度 $L$ 的闭游走。

== 共度质量一旦下降，清理命题怎样闭合

若 $S_T<=N^(4-zeta)$，却仍有 $N^(5+o(1))$ 个同线失败三元组，补三条基线后有 $N^(8+o(1))$ 种选择。重对损失 $N^(8-zeta+o(1))$，阻挡或重复基线损失 $N^(7+o(1))$。固定三线后至少 $N^(2-o(1))$ 个步骤，每对点至多 $T^2$ 次，每个见证在一条基线上至多 $T$ 种选择。配对平均度至少 $N^(1-o(1))$，指定标签代价 $N^(o(1))$，矛盾。

失败率超过 $1/10$ 的首点关联共 $o(E)$ 条。删除它们，再剥去低度点。两次剥离共损失至多 $E/8$，故余下至少 $E/16$ 条边。扩张在删标记*以前*的 $G$ 中完成，已足以违背 $J$ 无 $F$。$delta arrow.r 0$，故固定 $zeta>0$ 最终给出所需界。

#good　`Glue.placement`、`Glue.clean` 和 `Glue.after_marks` 给出从新鲜扩张到无 $H$ 的最后一步。后者取 $b=10v(F)$、可用阈值 $4b$，要求 $G'$ 在 $G$ 中有一份拷贝，$G$ 无 $F$，$v(R_1)<=v(F)$，最小度大于 $b$。对每个顶点，样本空间须满足 $8b d<|Omega|$，其中 $d$ 控制每个原子重数，且每条保留关联的坏样本对数至多 $|Omega|^2/10$。`Mass.Law.draw` 由共度下降、标记稀少和剥离给出该层所需的见证。

#code("theorem Law.draw (law : Law.{u,v} k) (hk : 10^40<k) (ha : R0.Legal a)\n    (hl : a+1=2*k) (e : Edge I) (hT : 2≤T) :\n    ∀ᶠ n in atTop, Draw (final (triple (small ha)) I) (numbered (Inc.graph I)) k T n")

#pagebreak()

#top[小于临界值的共度  /  §12][三个角色什么时候可以互换][TeX 2557–2747]

== 固定三线前，哪些失败事件必须同时成立

在路径数指数仍为 4 的类中最大化共度指数 $r$。选见证 $j$ 有 $N^(2+o(1))$ 个选择，每个给出 $N^(2+o(1))$ 个关联，故三次独立选择的指数为 8。$r=0$ 时只用给定次序失败。若 $r>0$，六种次序中任一种成功率有正下界，置换后都能在原次序取一个正下界。删掉低频点后用抽三对规则，得到 $N^(1-o(1))$ 个点，每个相异三元组都可扩张。所支持的关联 $N^(2-o(1))$ 多于基线数 $N^(2-r+o(1))$，足以嵌入 $F$。故此时可令六次序同时失败。

在基线三元组上有 $sum M_0$ 指数 8 和 $sum J$ 指数至多 $8-3r$，$J$ 只数不同见证。两个坏集分别用总组数和 $sum J$ 控制，选定同一组使 $M_0$ 指数至少 2 且 $J N^(3r)$ 不超过 $M_0$ 的指数。对六个投影同时二进分组，每次按原始频数门槛剥离，合计损失至多 $6 M_0/(log N)^10$。配对前仍有 $M_0$ 的指数。两点的频数 $D_(u v)$ 介于指数 $r$ 和 $2r$ 之间。

== 无入箭头与有入箭头

若从 $u$ 出发的伙伴数不大于 $sqrt(V)$ 的量级（按指数），画 $u arrow.r v$。$z$ 无入箭头时在 $z$ 配对。状态 $(x,x')$ 的平均度下界 $M_x^2/Z$ 指数至少 1，指定 $z$ 的代价为 $D_(x z)^2$，严格较小。给定 $z$ 后按两个完整组独立计。若 $D_(x z)$ 的指数恰为 $r$，固定见证改为先选另外两点，再选第二步，代价指数 $3r<1$。另一端同理。

每点都有入箭头，则有两个出箭头的点或一个有向三角形。把三式相乘即得各支持指数为 1，重命名后 $D_(x y),D_(x z)$ 都有指数 $1/2$。令 $D=D_(y z)$，将 $F_x$ 与 $F_(x')$ 的交按边数 $s$ 和较大部大小 $L_1$ 分组，保留 $P s$ 与 $N^2 D$ 同指数。写 $beta=min(1/2,1-2r)>r$。

*稀交集*　若 $s/L_1$ 的指数小于 $beta$，只用交集选 $z$，两步再从完整组中独立选。否则只须剥离到度至少 $s/(8L_1)$，共用 $x$。*密交集*　此时 $x'$ 只记重数，每个三元组固定一份见证。总边数指数至少 $2+r+2beta>3$。固定四坐标 $Q$ 后，删去重数小于 $N^zeta a(Q)$ 的组，利用 $sum a(Q)$ 指数至多 3 控制损失。指定 $x$ 后至多有 $a(Q)$ 个 $x'$。需分别从两个方向排除重复。这一步解释了六种次序都要保留阻挡集的原因。

#good　`Small.impossible` 处理 $0<r<1/3$。若当前档指数为零，截断反侧于 $N^(1/10)$，保留记录至多 $N^(39/5)$。总步数有指数下界 8，反侧尾和遂有指数下界 4，选出宽度指数至少 $1/10$ 的档。它只需进入正指数的两种情形，不会再用零指数结论。

#code("theorem impossible (hv : Ambient hn F J b m R)\n    (hl : ∀ᶠ i in atTop, Raw (hn i) (J i) (4*blockSize hn F i) (D i) (R i) (Z i) (L i))\n    (hc : Rate b (fun i => (L i).card) t)\n    (hw : UpperRate b (fun i => (witnesses (L i)).card) (t-3*r))\n    (hd : UpperRate b D r) (hz : UpperRate b Z 0) (ht : 2≤t) (hr : 0<r) (hu : r<1/3) :\n    False")

#pagebreak()

#top[小集上的统一二阶矩  /  §13][两轮限制怎样保留同一组假设][TeX 2749–2873]

== 区分两种共度

对每个 $omega_i arrow.r 0$，先在两侧所有 $|V|<=N^(2/3+omega_i)$ 的集合中取最大值。若没有统一正节省，取子列使该最大值指数至少 2。行、点依次分组，得到边指数 $E'=h+g+c$，点、行支持指数分别 $g+c,h+c$，度指数上界分别 $h,g$。$c>=0$ 来自简单性。初始 $g+c<=2/3$、$h<=1$、$E'+g>=2$，故 $g>=c$，$h>=3c$，两种度指数都为正。

在每轮限制中用 *当前子图* 的点对、行对共度，扩张可用性一律回到原图。假设 $g>=h$，相异行对给三阶矩下界
$ 3(E'+h)-4(h+c) = 2h+3g-c <= E'+2g. $
右边是 §11.5 的局部上界。得 $h<=2c$，与 $h>0$、$h>=3c$ 矛盾。故 $h>g$。改用点对共度 $a$，有
$ T_4=sum a(a-1)<= sum a^2 <= sqrt((sum a)(sum a^3)), $
从而指数至多 $2h+3g/2+c$。上下两次计算的共度方向不能交换。

== 下界 (13.1) 的配对费用

反设 $T_4$ 的指数小于 $2h+2g+u$，$0<u<g/4$。截断点、行路径的界为 $A=N^(h-c+u), B=N^(g-c+u)$。异常路径至多 $2T_4/A, 2T_4/B$。固定三个基点后至少有指数 $3h+g-2c$ 的步骤，按第三行配对。重复见证、重复坐标每步最多 $A^2, A B$。平均度指数下界为 $3h+2g-4c$。指定见证代价 $A^3 B$，指定共享行或下一坐标代价 $A^2 B^2$，分别节省 $g-4u,h-4u$。闭游走才给出矛盾。因此下界为 $2h+9g/4$，即 $c/g>=3/4$。

== 两次限制，第三张图取矛盾

保留四圈指数的共度类设修正量 $a'$ 和路径损失 $d'$。由 $g/4+d'<=a'<=c$ 得 $g'>=5g/4-a'>0$，$c'<=c-a'$，$h'=h-c+a'$。于是 $h'>=3c'$ 且
$ c'/g' <= (c-a')/(5g/4-a') <= c/g-1/4. $
从至多 1 出发两轮后至多 $1/2$，与 *末轮所得子图* 仍要满足的 $3/4$ 矛盾。

#good　`Rect.uniform` 由实际子图上的两次限制得到统一界，三阶矩来自 `Cubic.local_pairs`。`Cubic.moment` 将它用于每个满足大小条件的集合。`Moment` 里的抽象数值计算可另查，主证明走 `Rect` 模块的有限版本。

#code("theorem moment (h : Physical ha F G D b m R) : Pairing.uniformMoment b D")

#pagebreak()

#top[选圈与分色  /  §§14.1–14.2][为什么选过一次的 $C$ 可以重选][TeX 2875–2979]

== 最大化发生在定向以前

在包含两对相反顶点的 *完整* 有序四圈类上最大化 $kappa-lambda s$，$lambda=5/12$。两区间大小相同时按侧打破平局，不对实际共度再施加不等式。否则原稿第 3041 行用未定向、未着色的四圈总数回算时会缺少覆盖。由路径指数 4 的某类 $q_0>=1/3$ 和小侧计数得
$ 1/3 <= s <= r <= 1, quad 1/3+lambda(s-1/3)<=kappa<=s. $
写 $u=r-s, a_*=lambda u$。含指定 $r$ 类的所有组的小侧指数至多 $r$。故这些组的圈数总指数至多 $4+kappa+a_*$，该类共度和指数至多 $4+kappa+a_*-r$。这里允许别组在指定侧上的大小次序相反。

在行 $v$ 的邻域 $U$ 中，令点 $j$ 的局部度为过它的入选行数。优先把局部度较大者定为 $j$。分组后关联数、单关联选项数 $W$ 的指数为 $3-e_*,1+kappa+e_*$。从局部度和及单行最多 $N^(r+o(1))$ 个 $C$ 得
$ 0<=e_*<=r-kappa, quad 1+kappa+e_*-r <= G_* <= min(1,1+kappa+e_*+a_*-r). $
再按 $(v,j,z)$ 的选项数分组，保留总指数。最后才令每个留下的关联至少有 $W N^(-chi)$ 个选项，$chi arrow.r 0$ 应足够慢以吸收前面的损失。

== 原稿中为何可以重选共同点

三次独立选择给 $Z_*$ 指数 $6+3kappa+2e_*$。对每对行要求同在 $U$ 中的公共点数至多 $S=N^(a+o(1))$，$a=r-kappa-(e_*)/2$。三阶矩除以 $N^(2a+2zeta)$，补 $A,B$ 及一次选择，得指数 $5-2a-2zeta+2r+1+kappa+e_*$，正好节省 $2zeta$。先对三对全做，再用慢阈值。每个位置最初有指数至少 $r-a_*>=s$ 的选项，故可去掉禁用基点。

固定有补全的 $(v,j,z)$。从原始选项中取任一红且角色为 $C$ 的点。它不能等于 $A,B,j$。阻挡集依赖 $(x,y,z)$，但其中除 $j$ 外全蓝。不可扩张性与三项交集界也只依赖三行和 $v$，故替换后所有条件保留。新集合随 $(v,j,z)$ 变化，和 $(A,x),(B,y)$ 的补全无关。按其大小 $N^(r-a'+o(1))$ 分组，利用上述共度和与每项至多 $W^2 N^(o(1))$ 份补全得 $0<=a'<=a_*$。

#good　`Colour.replace_c` 与 `Colour.interval_weight` 核对上述局部条件下的替换和乘积计数。它们是独立的核查引理。主证明中用到 `Large.step_margins` 和下一段的分组。

*实际主证明。* 令 $q=(v,z,A,B)$。`Steps.levels` 首先按 $(q,i,C)$ 下实际的 $(x,y)$ 补全数分档，再按 $(q,i)$ 下留下的 $C$ 数分档，最后按 $q$ 下留下的见证数分档。首轮的键包含 $C$。后两轮用更粗的键，保留每个入选键下的所有步骤。`Steps.Whole.slice` 保证相应非空纤维不变。这条路线也允许不同 $C$ 有不同的补全集。

#route[*Lean 中的极值选择*　直接在有限表内最大化 $abs(Gamma_(a d))^12 / w_(min(a,d))^5$，$w_a=2^(a+1)$。交换两边时保留整档。设胜出组大小为 $M$、较小上端点为 $p$。非零档 $l$ 的路径数 $M_l$ 满足 $w_l^7 M_l^12 p^5<=(4 B M)^12$，$B$ 为档数。取同一子列的指数即得所需不等式，无须对未必封闭的极限类取最大。]

#pagebreak()

#top[固定两基点  /  §14.3–14.4][从加权配对中抽出一组稠密三元组][TeX 2981–3080]

== 原稿两次 Cauchy–Schwarz 的对象不同

按固定 $(v,A,B,z)$ 下每个见证允许的 $(x,y)$ 数分组，所有组共用同一区间，指数 $w<=2s$。再按见证集 $T'$ 大小分组，指数为 $t$。两次均按步骤计重，均不再限制 $C$。由 $(v,z)$、$A,B$ 和单组步骤数的上界
$ t>=r-a_*-2(s-kappa)+2e_*+a'. $
第一次对共同的 $C$ 做平方和。$i,i' in T'$ 为有序见证，要求互异，均允许 $C$。可选三元组的指数至少 $2t+r-2a'$，对角指数 $t+r-a'$，差 $t-a'>=2/9$。每个这样的三元组在删除重合前有指数 $2w$ 的配对。具体重数是两边补全数的乘积。

第二次固定 $(v,A,B,C,z)$。前四项至多指数 5，因定向后 $C$ 的局部度不超过 $i$ 的局部度，末项至多指数 $G_*$。配对总数下界 $P_*$ 的指数为
$ 2(6+3kappa+2e_*)-5-G_*=7+6kappa+4e_*-G_*. $
同见证至多 $Z_* p^2$，同一端的坐标重复至多 $2Z_* S p$。指数分别节省至少 $2/9$ 和 $7/18$。这里 $p$ 表示小侧共度上界，和 §4 的素数不同。

== 反向时必须重取阻挡集

$F_v (i,i',C)$ 数过三点的 *全部入选行*，不施加颜色与补全条件。令 $sigma=2(s-kappa)+2u/3$，固定 $f>sigma$，$f eq.not s$。若 $f>s$，由 $F_v<=p$ 结束。否则反设有正比例配对的 $F_v>=N^f$。三点改作 $R_0$ 的点，重新取此方向的阻挡集。未着色五元组指数至多 $4+kappa+r$。对这样的三点每组至少 $N^f$ 行，其中至多 $4b$ 受阻。每项至多 $(W p)^2 N^(o(1))$ 份补全，损失相对 $P_*$ 指数至多 $2(s-kappa)+a_*-e_*-f<0$。

选择较常见的类型，再固定一个 $(v,A,B,z)$，使之相对 *删重前* 配对数仍有正比例。按重数上界换回三元组数。取 $t_0=min(t,r-a')$，均匀无放回抽 $P$ 个见证。两相异见证同时入样概率为 $P(P-1)/(|T'|(|T'|-1))$，故能保留指数至少 $2t_0+r-2a'$ 的 $J$ 个三元组。

#good　`Large.t_estimate`、`eligible_margin`、`blocked`、`gain` 给出 $t_0-3a'+f-s>=f-sigma>0$。可扩张分支用右侧所有原候选对，抽三对规则给共同右对及指数至少 $t_0-3a'$ 的点，关联数比 $p$ 多一个固定幂次。

#route[*实际主证明*　`Steps.raw_card` 按共同键 $(q,C)$ 精确计数有序配对。`Steps.baseline` 在单个 $q$ 下估计删重前的总量。`Steps.paired` 证明删重后全局至少保留一半，`Steps.weight` 则逐组使用删重后的上界。两种量词不能交换。固定 $q,i,j,C$ 时删前的重数等式和删后的反例见第 49 页。]

#pagebreak()

#top[反向不可扩张  /  §14.4][两次独立选择与分块的期望][TeX 3082–3130]

每个三元组除 $z$ 外标记 $R=floor(N^f/2)$ 条过三点的入选行。$f>0$ 使这一数目远大于 $b$，此处尚不要求标记行均可直接使用。令 $d$ 为每个见证的 $C$ 选项上界，$p$ 为小侧共度上界。以
$ M=floor((J R)/(P d p)) $
为块大小。由 $J<=P^2 d$、$R<=p$ 得 $M<=P$。$M$ 指数至少 $t_0-a'+f-s>0$，故取整无碍。

== 行的抽取要在点的赋值之前

第一位置取相反坐标对 $(i',C)$。令 $m_X$ 为出现在三元组中且两点在行 $X$ 上的 *不同* 对数。每对至多在 $p$ 个行上，故 $sum m_X <= P d p$。对不同的 $X eq.not z$ 独立抽行，概率
$ rho_X = 1/R min(1,4P m_X/J). $
设点 $i$ 在 $d_i>=J/(4P)$ 个三元组中。标记 $X$ 的至多 $min(d_i,m_X)<=R d_i rho_X$ 个。对过 $i$ 的行求和，左边实际标记次数为 $R d_i$，故概率之和至少 1。覆盖概率至少 $1-exp(-1)$。若覆盖，将 $i$ 赋给固定次序中首条被抽到的过点行。赋到任一指定行的概率至多 $1/R$。

第二位置用相反对 $(i,C)$，在独立样本空间重复。两位置达到度门槛的三元组至少有 $J/2$ 个。给定其中任一，条件于另一个试验后，指定行的赋值概率仍至多 $1/R$。行重合或落入这份三元组阻挡集的代价至多 $(1+8b)/R$。所以两行互异且合法的概率大于 $1/4$。这一估计不需要同一位置的不同点之间相互独立。

== 按行分块，保留点的唯一归属

每行的已赋点依固定次序分块，最后一块外都填满。选中行数的期望至多 $4 P^2 d p/(J R)<=4P/M$。故两次的块数 $B_1,B_2$ 独立，均值至多 $5P/M$。对好三元组数 $Y$ 有
$ bb(E) Y >= J/8, quad (J M^2)/(400P^2) bb(E)(B_1 B_2) <= J/16. $
于是存在结果使差为正。每个三元组归到唯一块对，至少一个异行块对含 $J M^2/(400P^2)$ 个好三元组。最后分色，此次整个阻挡集为蓝。权重和常数只损失 $N^(o(1))$ 因子。

#note[*实际机验采用确定性分块*　另取正整数 $l,q,M$，使 $4P l<=J$，每个三元组至少有 $2q$ 条共同行，禁行集大小小于 $q$，且 $M d p<=2l q$。这里的 $M$ 可比上式小一个常数倍。每侧至少出现 $l$ 次的点各选 $l$ 个三元组，每个再取 $2q$ 个行标记。标记写成相反对与行的组合。同点每一行最多占 $l$ 个标记。每个标记内按至多 $M$ 点分块，故每侧块数至多 $2P l q/M+P d p<=4P l q/M$。两点都达到次数门槛的三元组至少有 $J/2$ 个。先避禁行，再令另一侧避开第一条基线，每侧仍有至少 $l q$ 份选择。双计得到某对异行块含至少 $J M^2/(32P^2)$ 个好三元组。详见 `Rich.concentrate`。]

#pagebreak()

#top[权重与关合  /  §§14.4–14.5][为什么按每张图的边数取倒数][TeX 3132–3196]

== 反向不可扩张分支的最后配对

对每个 $C$ 在两个块内构成二部图。每点最多对应 $d$ 个 $C$，故所有部大小的和至多 $2M d$。总边数 $E_1$ 至少与 $M^2 N^(r-2a')$ 同指数。按 $K=E_1/(4M d)$ 剥离，至少留一半。$K$ 指数至少 $t_0-2a'+f-s>0$。

设剥后第 $C$ 张图有 $e_C>0$ 条边，每一有序边对记权 $1/e_C$。同一 $C$ 的总权即 $e_C$。对于有限组可乘所有分母的最小公倍数，得到整数重数。闭游走使用状态数及各坏标签与度的比例，扩大相同倍数不会改变比例，亦不会增加状态数。此处不需要公分母为 $N$ 的有界次幂。

每个顶点的度至多 $min(M,e_C/K)$，因为它的邻点度都至少 $K$。重复坐标的比例至多 $2/K$。固定一个状态与 $C$ 后，两个下一坐标在各自的邻集中独立变化，指定其中一个至多占原权的 $1/K$。若直接指定 $C$，则上界
$ min(M,e_C/K)^2/e_C <= M/K. $
相对至少 $E_1/(4M^2)$ 的平均度，这至多有指数 $3a'-r<=-1/6$。此时见证行尚未指定，待闭游走完成后依次从 $R$ 条标记行中挑选，避开基线、已用线和 *缺失三元组* 的阻挡集。这样阻挡集只支付一次常数量级，不用让每个三元组预先避开所有其他三元组的禁集。

== 回到原方向，确定何时没有余量

按 $(v,A,B,C)$ 作不交并。状态数指数至多 $5+2G_*$，平均度指数至少 $D=2+6kappa+4e_*-3G_*$。指定 $z$ 或下一坐标代价至多 $(S p)^2$，节省至少 $1/6$。指定见证 $i$ 后，先在 $v,x'$ 上选 $i'$，按 $F_v$ 选 $z$，再选两行，指数至多 $r+f+2s$。

令 $Z=kappa-1/3-lambda(s-1/3)$，$B=3kappa-1+2u-3a_*+e_*$，则
$ B-sigma=(r-1/3)/12+5Z+e_*. $
三项都非负。除 $r=s=kappa=1/3$ 且 $e_*=0$ 外，可取 $sigma<f<B$ 且 $f eq.not s$。§14.4 删除的只是相对 $o(1)$，在此已经足够。删后才有指定任一见证的固定正幂次节省。

#good　`Large.fixed_colour_cost`、`close`、`cusp_identity`、`cusp`、`choose_threshold`。`Rich.sparse` 完成反向分支与加权估计。原方向在 `Pairing.pruned_pairs` 保留足量真实配对，再由 `Pairing.paired_walk` 得到所需长度的游走。

#code("theorem impossible {X I W : ℕ → Type*} [∀ n, Fintype (X n)] [∀ n, Fintype (I n)]\n    (b : Base) (D : ∀ n, Board (X n) (I n)) (T : ∀ n, Finset (Edge (X n) (I n)))\n    (H : ∀ n, SimpleGraph (W n)) (K g m budget : ℕ → ℕ)\n    {r s κ e G : ℝ} (h : WalkData b D T K g r s κ e G) (hl : Length b m)\n    (hc : ∀ᶠ n in atTop, Guarded (D n) (T n) (H n) (budget n) (2*(m n+1))) : False")

#pagebreak()

#top[临界点  /  §14.6][同一二阶矩必须覆盖四次删除][TeX 3198–3239]

临界点 $G_*=1$、$P_*$ 指数为 8、$D=1$、$sigma=0$。上页区间为空。把 $f$ 取为一个随 $N$ 减小的数代入只对固定 $f$ 已证的结论是不合法的。先对每个固定 $f>0$ 足够小时取得相对损失趋零，再作对角选取，给所有剩余配对同一个 $F_v<=N^(o(1))$ 上界。

== 候选集与权重的次序

固定 $v,i,C$，定义候选集 $V$ 为 $U$ 中异于 $i,C$、$F_v (i,i',C)>0$ 且满足统一截断的 $i'$。至多 $p$ 条过 $i,C$ 的行，每条入选行与 $U$ 至多交于 $N^(1/3+o(1))$ 点。因此 $|V|<=N^(2/3+o(1))$。交换两见证后同样成立，因 $F_v$ 统计的是对称的全体入选行。

先取一条覆盖所有集合大小的 $omega_i arrow.r 0$，再应用 §13 得 *同一个* 正节省，最后才减小到 $0<zeta<1/3$ 来支付截断上界的平方。记
$ Q(x')=sum_(i' in V ∩ N_G(x')) F_v (i,i',C). $
于是 $sum_(x') Q(x')^2<=N^(2-zeta)$。当 $Q(x')>N^(1/3-zeta/2)$ 时，其一次矩尾和至多 $N^(5/3-zeta/2)$。

== 为什么没有少乘一个坐标数

固定左端和第一见证的坏配对。先选 $v,i,C$，指数至多 4。尾和已经数入 $x',i',z$。下一步选 $A$ 与 $x$，由于实际配对中的 $x'$ 是入选行，$A in U ∩ N_G(x')$ 只有指数 $1/3$ 的选择。$x$ 过 $A,i$，至多 $p$ 个。最后选 $B$ 与 $y,y'$，指数至多 $1+2/3$。先对实际配对给出补全上界，再把非负尾和扩展到所有行。若直接声称任意行都只有 $N^(1/3+o(1))$ 个 $A$，会产生缺口。总指数
$ 4+(5/3-zeta/2)+2/3+5/3=8-zeta/2. $
分别交换状态端和见证位置，共四个坏集，取并即可。保留下来的任一状态，指定任一见证至多 $N^(1/3-zeta/2) p^2$ 种，指数 $1-zeta/2<1$。四项条件必须同时保留，才能在双向闭游走时随时指定两种见证。

#good　`Boundary.small`、`weighted`、`tail`、`one_position`、`four_positions`、`prescribed` 以及 `Large.critical_data`、`boundary_saving`。终证中 `Cubic.moment` 给统一二阶矩，`Pairing.critical_prune` 执行临界删除，`Pairing.impossible` 将保留下来的游走与真实阻挡约束合成矛盾。

#route[*切换阈值的量词*　`High.vanishes` 对每个合格的固定阈值和每个固定自然数精度给出最终坏对比例界。临界点先对 $0<f<1/3$ 中每个固定 $f$ 使用，再由 `Pairing.diagonal_limit` 选同一慢变阈值。不能对四个位置各自挑不同子列。]

#pagebreak()

#top[改造一  /  §§4–6][同一整系数系统与可变共同水平][对应第 9–10、18–19 页]

#note[原稿选一个光滑的循环不变完全交。Lean 改用一组固定的整系数多项式，允许水平随模型变化。为使上界能读回同样的信息，选择时必须同时保证直线限制和不同水平间的射影分离。]

== 鸽巢下界为何恰好够用

设 $K/L$ 是 $k$ 次有限域扩张，$abs(L)=m$，$tau$ 的不动域为 $L$。令 $f=(f_1,dots,f_117)$ 为 $k$ 组二维输入上的循环不变整系数多项式。每个仿射点 $P in K^2$ 产生
$ s(P)= f(P,tau P,dots,tau^(k-1) P). $
应用 $tau$ 只将这些输入循环移动一次，所以 $s(P) in L^117$。共有 $m^(2k)$ 个点，至多 $m^117$ 个水平，故至少一个水平包含 $m^(2k-117)$ 个点。任意子集仍有这同一份水平见证。`Level.abundant` 由此完成点数供给。

== 必须对所有水平同时作的选择

把单项式写为可带空位的词，空位值为一。每个词在 $k$ 次循环移位上求和。特征零下，对有限批不同轨道，可为某一目标点乘上逐点分离的一次式，在其余点消失，再作循环求和。目标点可能有稳定子，其正整数重数不会消失。因此不同轨道给出的求值行线性独立。

固定任意 $k$ 条参数化直线，只看非极点的仿射值。每一列的参数可固定，也可取自同一组 117 个变量，允许重复。`Slice.Good` 要求每种取法和每个共同水平只产生有限多种输入元组。这里计的是实际输入，未使用的自由变量不参与计数。

#good　若有无限切片，可在一般系数下选 $N>7k+117$ 个不同轨道的解，每次引入一个新的独立标量。共同参数至多 $7k+117$ 个，所有输入至多再需 $117N$ 个数，独立约束却有 $117N$ 条。剩余自由度不足以容纳 $N$ 个独立标量，矛盾。

#sma[`OrbitRows.necessity` 给出独立约束。`QE.Uniform.specialize` 在两类要求同时建立之后，将一般系数一次转为整数，在所有充分大特征中保留结论。不得先分别定两组系数，再将其当成同一组。]

#code("def same (f : System k) (c : ℕ) : Condition k :=\n  fun T S => c<ringChar T.K ∧ ∃ t : Fin 117 → T.K,\n    ∀ p∈S, score f (twist (Outer.rot T) p)=t\n\ntheorem abundant (f : System k) (c : ℕ) : Abundant (same f c) c")

#route[*为何图仍能固定*　`same` 的存在量词在每个模型内。一次赋值可以另选模型和水平，但不能把同一批点拆到几个水平。检验是否允许时，量化的是整个类。因而清单只依赖已定的 $k,f,c$ 和预算。]

#pagebreak()

#top[共同水平方案  /  §§6.1–6.3][有限纤维如何变成同一个自同构][对应第 18–19 页]

记 $b=(k-1)/117$，$u=2k+1$。取 $b$ 行 $k$ 列、每项 $u$ 个系数的多项式阵。固定至少一个输入坐标。`Fibre.exception` 给出一个非零例外多项式，使例外集外的这些纤维全部有限。次数界在具体域、水平和直线之前统一给出。

== 用代数独立性处理退化纤维

假设一般系数的某个纤维无限。尽量固定更多坐标并保持无限。余下 $j$ 个活动坐标，$1<=j<=k-1$。任何活动坐标再固定一个值就只剩有限多个解。因此可逐次取 $u$ 个解，使各活动坐标在这批解上分别互异，并带来 $u$ 个相对于系数的新独立标量。

令 $e=min(j,117)$。记录非活动输入和各解的活动输入，花 $k-j+u j$ 个数。记录非活动多项式系数花 $b(k-j)u$ 个数。每个解每行再记 $j-e$ 个活动输出，花 $u b(j-e)$ 个数。其余输出由 `Slice.Good` 落在已知域的相对代数闭包内，Vandermonde 插值恢复全部系数。合计
$ k-j+u j+b(k-j)u+u b(j-e) < b k u + u, $
因为 $b e>=j$ 且 $u>k$。与独立性矛盾。消量词给出统一次数的例外式。

== 一次固定试验，再读每个元素

指定富线上先取两个实际点归一化。单个参数的关联见证费用为 12。用对角有限界 $Z$ 和 $Z+1$ 个互异参数，选一个被移动的 $zeta$ 并保留这条检验。因 $k$ 为素数，其 $k$ 个共轭互异，故共轭扰动矩阵可逆。

有限网格中至少一组扰动落在例外式之外。先为所有试验取一组共同起点，用二阶矩保证每一试验的输入集 $S$ 都满足 $abs(S)^(3k)>q$。通过有界析取选一个试验贯穿后续全部读取。再以同一组权重表示每个域元素，送进第 16–17 页的选择引理。

#good　`RichLine.reads` 保留任意预定的后续一致性，得到 $tau^k=1$ 且 $tau zeta!=zeta$。所需初始预算依赖固定公式、整系数和后续预算，不依赖恢复域的大小。

#code("theorem exception (n : ℕ) (L : Finset (Fin k)) (hL : L.card<k) (hk : b*117+1=k) (hm : k<m) :\n    ∃ D, ∀ (K : Type) [Field K] [IsAlgClosed K] (a : Param k n → K)\n      (d : Frame k K) (t : Fin 117 → K), Good a → Proper d →\n      QE.Bound D (badSet n b m L K (setup a d t))")

#code("theorem reads {k n c : ℕ} [NeZero k] (hk : Admissible k)\n    {f : Param k n → ℤ} (hs : Sliced f c) :\n    ∃ p : ℕ, ∀ C : ℕ, p≤C → Reads (Level.same (toSystem f) C)")

#sma[前一签名中的 $n$ 是单项式词长，$m$ 对应本页的 $u$，$L$ 为允许变化的下标集，实际活动的部分可更小。后一签名的 `Reads` 量化次序为“任给保留预算，存在起始预算和域大小下界，对所有满足条件的点表、线表及其富线成立”。]

#pagebreak()

#top[共同水平方案  /  §6.4][射影分离同时容许两种水平][对应第 19 页]

置 $d=2k-117$。两套仿射线性式各把同一个 $z in K^(2k)$ 送到 $k$ 组三维齐次向量，并各有一个水平 $t,t'$。共同参数数目为
$ H=2(3k(2k+1)+117), quad N=H+7k+118. $
取第 42 页的单项式长度 $2N k$。`Separation.choose` 对每个给定的 $k>=118$ 一次选取整数系数和特征阈值，同时得到直线条件和以下性质。

== 两种轨道情形都要排除

要求两套射影像各自对输入单射，且对每个循环移位，至少在一个输入上有一列不成比例。只保留两边均无极点且分别落在指定水平的输入。主张任意 $d$ 坐标上的投影都满足非零多项式方程。

若有一个投影没有这种方程，先分为同轨和不同轨两片。若两片各有方程，乘积即可。故一片仍没有方程，消量词允许逐次选出 $N$ 个解，各提供 $d$ 个新独立坐标。事先禁止与此前两边任何像同轨的新输入。每个轨道大小至多 $k$，单射性使禁集有限。

*不同轨*　共 $2N$ 个轨道，各对 117 个系数行给出独立约束。必须有 $N d+234N<=H+2k N$，与 $H<N$ 矛盾。

*同轨*　每个解有一个实际重合的移位。对该移位，存在另一个输入使某个二阶子式不为零。这个非零多项式在当前解上为零，故每个解至多需要 $2k-1$ 个超越参数。必须有 $N d+117N<=H+(2k-1)N$，同样矛盾。不同解允许使用不同移位。

== 从投影方程到点数

`Separation.estimate` 给出统一次数 $D$。`ThinGrid.bound` 在大小为 $m$ 的网格上给出 $(D+1)^(2k)m^(d-1)$ 的上界。按末坐标归纳，纤维至多 $D$ 的直接计数，较大的纤维迫使原方程的每个系数在底点消失。选一个非零系数即可少用一个投影坐标。

#code("def Chosen (a : Param k n → ℤ) (p : ℕ) :=\n  ∀ (L : Type) [Field L] [IsAlgClosed L], p<ringChar L →\n    Slice.Good (Int.castRingHom L ∘ a) ∧ Separates (2*k-117) (Int.castRingHom L ∘ a)\n\ntheorem choose (hk : 118≤k) : ∃ (n : ℕ) (a : Param k n → ℤ) (p : ℕ), Chosen a p")

#code("theorem bound [Fintype I] (he : 0<E.card) {S : Finset (I → K)}\n    (hs : ∀ z∈S, ∀ i, z i∈E) (h : Narrow S d D) (hd : 0<d) :\n    S.card ≤ (D+1)^Fintype.card I*E.card^(d-1)")

#sma[`Narrow` 对每一种坐标选择给一个消失于投影的非零多项式，次数至多 $D$。允许重复选坐标。`ThinGrid.bound` 在无限系数域和非空有限网格上使用，投影方程的系数无须属于网格中的有限域。]

#pagebreak()

#top[共同水平方案  /  §6.4][从有限样本恢复同一射影变换][对应第 19、44 页]

== 几何唯一性只在首分量上使用

设恢复域 $R$ 的阶为 $q=m^k$。用被 $tau$ 移动的元素的共轭作 Vandermonde 变换。`FieldGrid.cover` 将仿射点单射到固定域的 $2k$ 维网格，实际共轭输入由一组固定的可逆线性式给出。

若两个候选矩阵组的首分量射影不同，零移位的分离可由四个仿射点验证。非零移位只需独立改变一组输入。先丢掉至多 $q+1$ 个无穷远点。每边每因子再丢至多 $q$ 个极点，允许矩阵定义在代数闭包中。剩余的富点数仍超过第 44 页的界。`Projective.unique` 遂排除首分量射影不同的两解。这里尚未保证解存在。

== 样本长度不能随域增长

将各分母之积记作 $D$。每个字母乘其余分母，空位乘 $D$。在无极点处，清分母所得等式恰为原式乘 $D^u$，$u$ 是词长。把每个等式按未知参数展开，选取张成单项式评价行空间的实际输入。117 个等式分别取行，合并后重复取实际点，补齐到预先固定的长度 $M$。样本解必须在样本上无极点。向整表推广的只有多项式等式，故只在各自的非极点读回原式。

== 先把存在传入，再把约束传回

1. `Projective.actual` 用局部逆矩阵、它的共轭和同一局部水平给出样本解，费用 $h=M(6+k(3k))$。由消量词先把存在性送入恢复域的代数闭包。
2. 对任一解施以 Frobenius，仍是解。首矩阵只差标量，除以一项非零条目后所有比值都在 $R$。取所得矩阵的逆为 $V$，其余分量和水平都不必下降。
3. 再把“任意样本解的首矩阵 $A_0$ 满足 $A_0 V$ 为非零标量矩阵”送回全部局部配置。若两项测试的费用为 $r,u$，要求最终一致性 $b$，预留 $r+h+b(u+h+1)$。`Projective.comparison` 执行这次统一。

#good　`Projective.goal` 联合两项几何条件、读取、抽样与下降，给出 `Level.Goal k`。

#code("theorem sample [NeZero k] (f : Param k n → ℤ) :\n    ∃ m : ℕ, ∀ {K L : Type} [Field K] [Field L] (g : L →+* K) (τ : L ≃+* L)\n      (P : Finset (L × L)), P.Nonempty → Determined (Int.castRingHom K ∘ f) τ g P →\n      ∃ v : Fin m → L × L, (∀ i, v i∈P) ∧ Unique f (imagesOf g (inputs k τ v))")

#code("theorem comparison (f : Param k n → ℤ) (m h b : ℕ) :\n    ∃ l : ℕ, ∀ {R I J : Type} [Field R] [Fintype R] {Y : Condition k}\n      {x : I → Vec R} {j : J → Vec R} {τ : R ≃+* R} {Γ : Set (Scene Y R → Prop)}\n      (s : Sample k m R),\n      base Y x j ⊆ Γ → Cons Γ l → Named Γ τ →\n      Witness Γ h (Actual f s) → Unique f (imagesOf (QE.up R) s) → Unified Y x j b")

#sma[`Unique` 只说两份合格样本解的首矩阵表示同一射影变换。`Witness` 的实际见证与两次有界消元转移保证存在和一致。`Unified` 同时保留外层自同构和矩阵，随后才能读取线的截距。]

#pagebreak()

#top[证据  /  01][从主定理沿证明项反查][ProofPaths.md　·　MainDeclarations.tsv]

`TraceProof.lean` 读取已经编译的声明，递归列出类型和证明正文直接引用的常量，包括编译过程中生成的辅助定理。以 `Result.theorem_1_1` 为起点，涉及 880 个项目模块、5,255 个清单内声明。连同自动生成的项共 8,583 个项目常量。这里的统计遇到项目之外的声明就停止，独立类型检查则继续到全部上游依赖。

== 上下界中的两种单图检验

从 `Result.all` 往下看，`Level.lower` 对已选模型构造实际图。经 `PlaneModel.Abundant.ordinary`、`PlaneModel.avoids` 和 `Suitable.free` 到 `Catalog.rejected`。若有拷贝，将在同一模型中读出一个不允许的项目。

另一方面，`Level.result` 经 `PlaneModel.Ready.result` 取到 `Certificate.read` 和 `Catalog.result`。后者经 `GeoMix.plane`、`ForestFill.host` 到 `Plant.host`。若局部可行性失败，宿主中完成的是所有组件的一次共同单射。不能只得到清单某一项的同态。算术上界则经 `Project.Rigidity.counting`、外层和内层恢复到 `Readout.arithmetic`。

== 高共度估计与清理是两条依赖

#code("Result.all → Mass.eventually_law → Mass.no_sequence → Mass.impossible\n  → Subcritical.sparse → Subcritical.Start.eliminate\n  → Subcritical.Start.strictly_positive → CycleGroup.impossible\n  → CycleGroup.Race.impossible → CycleGroup.Race.eliminate\n  → Pick.Winner.impossible → Pick.impossible → Steps.impossible\n  → Steps.leveled → High.impossible → Cubic.impossible")

从这里一支到 `Cubic.moment`，给出统一二阶矩。另一支到 `Pairing.impossible`，经 `paired_walk`、`pruned_pairs`、`both_small`、`witness_saving`、`critical_saving` 到 `critical_prune`。小共度分支从 `Subcritical.Start.strictly_positive` 经 `Subcritical.Start.impossible` 到 `Small.impossible`。

#code("Catalog.result → Wire.after_two → Mass.Law.upper_two → Mass.Law.draw\n  → Core.draw_of_estimates → Core.to_clean_copy → Glue.unmarked_free\n  → Glue.after_marks → Glue.clean")

#note[`Glue.clean` 在可用性、避让和嵌入数据给定后完成最后清理。与之配套的 `Mass.Law` 由上面第一条链证明。`Mass.cleaning` 是另一个已证入口，实际主证明不经过它。]

#sma[`MainEdges.jsonl` 保留项目内引用和第一层上游名称。`ProofPaths.md` 显示最短路线。共同水平和素数幂入口分别通到 `Separation.choose` 和 `Aux.automatic_degree`。主定理直接引用 `Aux.ordinary`，再到上游 `StrongPNT`。]

#route[*单独核对证明正文*　`trace_terms.py` 从主证书的原始数据重建 8,583 个项目常量的 363,441 条直接引用，逐项吻合。再只沿定理的证明值查找，跳过全称式、绑定变量和局部定义的类型注记，剔除在父定理陈述中出现的子定理。指定的 60 处均能抵达，包括 `Steps.levels`、`Steps.weight` 及相距主定理 23 步的 `Pairing.critical_prune`。这说明证明中确有引用，不判定它在逻辑上不可替代。]

#pagebreak()

#top[证据  /  02][从源码复跑并核查公理][Irrational-Turan-Lean4-Verified-v31]

在 Linux 上准备 Bash、Git、Python 3、zstd 和 elan，或使用相同的 Lean 发行版。先解压源码包，进入有 `lakefile.toml` 的目录。首次运行须联网取得依赖。建议留出至少 20 GiB 磁盘和 10 GiB 内存。保留一份原始解压件，运行时会重新写入日志。请勿更新版本锁。

#code("sha256sum --check --quiet SHA256SUMS\nbash reproduce.sh\nbash ratios.sh\nbash inspect.sh")

第一条核对交付文件。第二条检查上游文件、清单、版本锁，编译全部项目子模块并按清单核查声明。第三条单独检查同图极限推论。第四条重建上一页的引用关系。若已有同版本的依赖与对象缓存，第二条可改用 `bash reproduce.sh --cached`。

== 锁定的数学环境

#sma[Lean 4.36.0　`611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`

mathlib　`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`

LeanArchitect　`b471dd8ff6d67365584217c059b8cd138b555ab6`

Prime Number Theorem and More　`471f10c8164d59ed782680c5cd5d884e632e43c9`]

此次在全新项目目录，用已装好的指定 Lean 发行版，重新获取十项锁定依赖并核对提交与受版本控制的文件。mathlib 使用官方预编译缓存。14 个上游素数定理模块随源码原样附入，重新编译。其逐文件散列、引用资料及 Apache 2.0 许可证在 `pnt-provenance/`，作者信息依该项目提供的 Alex Kontorovich、Terence Tao 和合作者资料。

== 读日志时要核对什么

`Audit/` 有 897 个模块，清单内有 5,536 个声明，其中 3,524 条定理。对每项执行 `#check @` 和 `#print axioms`。`Consequences.lean` 另有三条定理。数字不含自动生成的项和上游模块。 `Signatures.md` 按模块给出 Lean 打印的类型。节号对照见 `Scope.md`。

#sma[原批次打印 `Transport.ready_large` 名称时达到打印器的递归上限。主证书包的 `SignatureSupplement.lean` 用完整类型重新检查了它，并补印原先隐藏了证明参数的 24 条签名。25 项公理清单与原记录一致。]

#code("'Turaudit.Result.theorem_1_1' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Turaudit.Result.ordinary_hosts' depends on axioms: [propext, Classical.choice, Quot.sound]\n'Turaudit.Result.copy_iff' does not depend on any axioms")

#note[这三项分别为命题外延、经典选择与商的相等性规则。没有引入主定理、几何界或解析界作为新公理。`verification/` 中的 `sharp.log`、`hosts.log`、`ratios.log` 及 `explicit.log` 分别用于双边界、普通宿主、同图推论及不依赖定量素数定理的弱结论。]

#pagebreak()

#top[证据  /  03][直接核验导出的证明][Irrational-Turan-Lean4-Certificate-v31]

完成前页的源码检查后，运行以下命令。先单独建立只导入 mathlib 的参考命题，再导出六个结论、一条定义和它们的全部传递依赖。两个压缩文件均须使用新路径。已有离线证书时可以跳过生成步骤。

#code("bash reference.sh reference.jsonl.zst\nbash independent.sh --keep\nbash compare.sh")

== 先核对命题的含义

`Reference.lean` 与 `ReferenceNotation.lean` 仅依赖 mathlib，排除本项目。六个命题 $P$ 分别写在恒等函数 $P arrow.r P$ 的定义域中，防止 Lean 将数字的类型类证明提取为不同名称的辅助引理。`CheckPresentation.lean` 用 `rfl` 逐一核对与原始命题相等。`Compare.lean` 以导出的定理类型构造恒等函数，逐一要求类型和函数体都相同。`Lake.Check.compareAt` 再比较命题依赖及三公理，替换清单为空。`checkAxioms` 反查六个证明。

#sma[`theorem_1_1` 逐素数双边界　·　`one_graph` 存在单图　·　`ordinary_hosts` 普通宿主

`limit_explicit` 对数极限　·　`arbitrarily_close` 趋近 $3/2$　·　`same_graph_limits` 同图推论]

== 再检查每份证明

`nanoda_bin` 是独立的 Rust 类型检查器。配置中只列前页三项公理，其他公理一律报错。`leanchecker --from-export` 由 Lean 自己从空环境对同一份导出重新检查。两项检查均须通过。查看 `verification/independent.log` 中的实际命题和 `verification/kernel.log` 的内核结果。打印出来的下划线只隐藏证明正文，不影响送入检查器的数据。

#code("Checked 93067 declarations with no errors\nLean default kernel accepts the solution")

证明流中有 14,411,934 个表达式节点和 89,819 条声明记录。将归纳类型块内的类型、构造子和递归器分别计数，得到 93,067 个常量，恰与 Nanoda 一致。另有一次反向测试把参考文件本身交作解答，比较程序因缺少主定理而拒绝。见 `verification/negative.log`。

#sma[未压缩参考文件的 SHA-256

`12dde90b1348335bfaf6e151ee0afaf2a7f3eb246b8544a6ad37fa4ee6e57d72`

未压缩证明文件的 SHA-256

`a1f7bc33c7a8e254eb1885418d21833e3852e5ff4198909346e44fff56104f77`]

#note[*离线入口*　用官方 Linux 版 Lean 4.36.0、Bash 和 zstd，进入证书包执行 `bash verify.sh`。无需获取 mathlib，校验的参考文件已在包内。若要核对参考文件来源，请从源码包执行 `reference.sh`。]

#sma[同一证明流还通过了 `lean4lean`、`leanchecker-paranoid`、`con-ron` 和 `con-leche`。各程序对商类型的计数不同，详见主证书包的说明与 `verification/extra.log`。对照英文原文的工作见第 2–45 页。原稿指定的几何簇与新构造中的模型范围有差异，不能由软件检查反推二者相同。]

#pagebreak()

#top[证据  /  04][固定共同点后的配对重数][补充核查　·　FibreReadout.lean]

本页的 14 条定理单独导入主项目的 `Audit.StepSurvey`。它们用主证明中实际定义的步骤、配对和删除条件检验第 37–38 页的论证。主定理和主证书保持不变。

== 删重前有等号

任取有限步骤集 $S$。一步记作 $(q,i,C,x,y)$，其中 $q=(v,z,A,B)$。集合已经过着色和其他限制，允许这些限制依赖 $C$。令 $E_S (q,i,C)$ 为具有指定前三项的步骤。固定 $q,i,j,C$，以 $B_S$ 记 `raw S` 中极点为 $q$、反向三元组为 $(i,j,C)$ 的配对集。则
$ |B_S| = |E_S (q,i,C)| dot |E_S (q,j,C)|. $

给定两步，函数 `link` 将其合成一个有序配对。两步共用 $(q,C)$，分别读取两半便可还原。反过来，每个原始配对都能读出两份合法步骤，再合成后仍是原配对。等式还包括一侧为空和两见证相同的情况。见 `fixed_image` 与 `fixed_product`。

== 三次分组共用一组参数

`cuts` 和 `certify` 证明存在 $U subset.eq S$ 及正整数 $P,d,w$，满足
$ |S| <= (1+floor(log_2 max(1,|S|)))^3 |U|. $
对 *所有* $q,i,j,C$，只要 $U$ 上两侧补全集都非空，它们就分别等于 $S$ 上的整份补全集。于是 $B_U=B_S$，并且
$ w^2/4 <= |B_U| <= w^2. $
这里 $w$ 是有限计数中的上端点，和第 38 页的幂次记号有别。先按 $(q,i,C)$ 分档，后两次以 $(q,i)$ 和 $q$ 为键。对每个留下的键只保留完整纤维，故三次分档的总损失只含三项对数因子。

== 为什么删重后只逐组取上界

`off_diagonal_example` 取 $q=(0,1,2,3)$、$i=4$、$j=5$、$C=6$。左右两步的行坐标分别为 $(7,8)$ 与 $(7,9)$。见证相异，原始重数是 1，但首行重复，删后该组为空。它反驳把乘积等号搬到删后的一般推论。实际使用的 `Steps.paired` 对所有配对合计控制损失，`Steps.weight` 对删后各组只取上界。两者与这个例子相容。

#note[*复跑*　补充包中执行 `bash verify-fibres.sh`。独立导出含 6,353 个常量，Nanoda 与 Lean 空内核均已通过。用 `python3 trace_terms.py` 加上主证书的解压目录，可以另查第 46 页的 60 条证明路径。]
