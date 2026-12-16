# 单个禁止图的无理 Turán 指数  ·  Lean 4 证明与独立核查  ·  v31

本包只处理 44 页讨论稿 **An irrational Turán exponent for a single forbidden graph**。在 Lean 中已经证明 Theorem 1.1 的存在结论，包括固定同一有限图和在每个充分大阶数上的严格双边界。形式证明采用共同水平向量和素数幂，重新确定了禁止图。由此不能推断原稿中提前指定的几何簇与图也满足每个辅助结论。原文未改动。

## 第一次阅读

1. 看 Reference.lean 的 GoalMain 和 OrdinaryProblem。该文件与 ReferenceNotation.lean 仅依赖 mathlib，给出极值数写法和任意简单图写法。先确认这是否就是要核对的数学命题。GoalOne 排除条件空真的可能。
2. 看 Audit/IrrationalSharp.lean、Audit/OrdinaryHosts.lean 及其实际输出 verification/sharp.log、hosts.log。前者是主定理，后者展开了普通宿主、无向边数、禁止图、含圈、无四圈与单射保边映射的含义。
3. 看 Progress-zh.md 与中文报告，按节查 Scope.md。Sharp-zh.md 解释两处改造和素数幂的覆盖证明。其余 *-zh.md 是先前阶段的工作记录，涉及当时未解决的条件时以本版的最终签名和日志为准。
4. 看 ProofPaths.md 的两条配对和清理路线及单图的两个方向。正式证明完全包含在工程内。无需其他稿件或先前快照。
5. 单独的证书包 Irrational-Turan-Lean4-Certificate-v31.zip 供不打算重新获取 mathlib 的读者使用。本源码包可以从头生成两个导出文件并复核内容。

## 准备环境

在 Linux x86_64 上使用 Bash、Git、Python 3、coreutils、zstd 和 elan，或直接将官方 Lean 4.36.0 发行版的 bin 加入 PATH。首次安装需要联网。建议至少预留 20 GiB 磁盘及 10 GiB 内存，资源紧张时可设 LEAN_NUM_THREADS=2。进入解压后的含 lakefile.toml 的目录，保留一份未经改写的副本。执行脚本会重新生成 verification/ 内部分日志。不要执行 lake update。

    sha256sum --check --quiet SHA256SUMS
    bash reproduce.sh
    bash ratios.sh
    bash inspect.sh

reproduce.sh 按清单获取十项锁定依赖并检查提交和跟踪文件，使用官方 mathlib 缓存，重新编译随包提供的 14 个素数定理模块及项目代码，再核对逐条声明和公理。仅当依赖和预编译缓存均已到位，才使用 bash reproduce.sh --cached。ratios.sh 构建并检查 Consequences.lean 的三个推论。inspect.sh 读取 Lean 环境中类型和证明正文实际引用的声明。它在项目外部的声明处停止。独立证明检查会继续读取上游依赖。

## 用独立命题与两种类型检查器复核

先完成上面的构建。下面两条导出命令要求目标文件尚不存在。第三条可以反复运行。

    bash reference.sh reference.jsonl.zst
    bash independent.sh --keep
    bash compare.sh

- reference.sh 对 Reference.lean 另行构建。搜索路径中只有临时目录、Lean 及 mathlib 所需的上游依赖。这两个独立参考文件将六个待证命题 P 写作恒等函数 P → P 的定义域，没有借用工程的证明。若直接使用 def goal : Prop := P，Lean 可能把重载数字要求的证明抽取为具名引理，导致在定理的类型处仍然内联的同一表达式无法逐项比较。CheckPresentation.lean 保留最初的六份命题写法，在隔离命名空间里逐一用 rfl 核对相等。初始写法和最初的语法差异记录在 evidence/Reference-initial.txt 及 numeric-abstraction.log。Reference.lean 仅为这六个恒等函数关闭了建议将证明定义改写为定理的风格提示。没有关闭类型检查或修改证明流。
- independent.sh 导出六个定理、一项定义及全部传递依赖。先用独立的 Rust 检查器 Nanoda 验证，再让 Lean 自身的 leanchecker 从空环境重放同一数据。nanoda.json 只允许 propext、Classical.choice 与 Quot.sound。打印时隐藏的证明正文仍交给检查器。省略 --keep 则在检查完后清除临时导出，无法直接接下一步。
- compare.sh 独立解析两个导出，将定理类型写成对应的恒等函数，严格比较这六个函数的类型和正文，并从类型常量与三项公理开始调用 Lake.Check.compareAt，定义和定理替换清单均为空。另检查导出中所有公理及六个证明的公理依赖。命题一致性与证明项正确性须分别核对。
- 可选的反向测试为 bash compare.sh reference.jsonl.zst reference.jsonl.zst。命题文件没有主定理证明，故应非零退出并指明缺少定理。见 verification/negative.log。该文件记录预期的拒绝。

## 证据索引

| 位置 | 内容 |
| --- | --- |
| Review-zh.typ | 对应中文审计报告的 Typst 源文件。编译报告可用字体见文件开头。构建 Lean 不依赖报告或原稿 |
| evidence/inputs.json、source-pair.log | 两份输入的标识和 SHA-256，逐页比较原 PDF 与由 TeX 生成的 PDF。四列分别为提取文本、144 dpi RGB 像素、解压页面内容流和链接数量，1 表示相同 |
| check-report.py、verification/quotations.log | 报告中 34 段声明引文与项目源文件的位置核查。可运行 python3 check-report.py |
| declarations.json、AuditChecks.lean、Signatures.md | 897 个 Audit 子模块中 5,536 个显式声明的定位、检查命令和打印类型。含 3,524 条 theorem。另有 Consequences.lean 中三条。统计不含上游和自动生成项 |
| MainEdges.jsonl、MainDeclarations.tsv、ProofPaths.md | 主定理用到的项目常量与直接引用、具名声明、代表性路径 |
| verification/cold.log、cache.log、dependencies.log、build.log | 新目录获取依赖、官方缓存、锁定版本、完整构建结果 |
| verification/axioms.log、sharp.log、hosts.log、ratios.log、explicit.log | 逐声明公理及关键定理、同图推论与弱版极限的签名和公理 |
| verification/reference.log、standalone.log、compare.log、independent.log、kernel.log | 独立命题两次导出结果逐字节相同、命题及常量比较、独立检查器和空环境内核验证 |
| inventory-export.py、verification/countref.log、countproof.log | 可选的 JSONL 结构清点。执行 zstd -dc certificate.jsonl.zst \| python3 inventory-export.py proof。仅作格式、名称和计数复核，类型检查由专门程序完成 |
| pnt-provenance/ | Alex Kontorovich、Terence Tao 及合作者的 Prime Number Theorem and More 的许可、引用资料与原样收录的 14 个模块的上游版本和散列 |

固定 Lean 4.36.0 提交 611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9。mathlib 为 fc4f59e577feb1a4956671bc04ac18aaaf8cd842。LeanArchitect 为 b471dd8ff6d67365584217c059b8cd138b555ab6。Prime Number Theorem and More 为 471f10c8164d59ed782680c5cd5d884e632e43c9。SHA256SUMS 覆盖本压缩包内除清单自身以外的每一份文件。
