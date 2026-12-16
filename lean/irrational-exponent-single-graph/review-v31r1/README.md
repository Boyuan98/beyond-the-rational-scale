# 单个禁止图的无理 Turán 指数 · 报告修订与配对补充核查 v31.1

与 44 页英文讨论稿 *An irrational Turán exponent for a single forbidden graph* 及主证书 v31 配套。先读本包 49 页中文报告第 1–3 页、第 37–38 页与第 49 页。第 46 页给出主定理引用路径，47–48 页说明主证明复核方法。主定理、主证书、原有项目和论文均未改动。主包和原始源码包中仍附 48 页初版报告。关于分组过程和哪些引理进入主证明，请以这份修订报告为准。

## 更正的内容

初版第 37 页把主证明的分组概括成只使用不含共同点 C 的键。第一轮实际固定 (q,i,C)，按补全 (x,y) 的数量分档。第二轮固定 (q,i)，按剩余 C 的数量分档。第三轮按 q 分档，比较剩余 i 的数量。q=(v,z,A,B)。留下的每一份 (q,i,C) 补全集均保持完整。原稿局部重选 C 的论证另有检查引理，但主证明使用上述分组，允许不同 C 有不同补全集。

给定 q,i,j,C，删重前的有序配对数等于左右两份补全数的乘积。删重后，固定一组只需上界，保留量用全体配对的估计。即使 i 与 j 不同，若两边都被迫用同一首行，这一组也可能从 1 对变成 0。第 49 页的例子检验把等号推到删重后的错误加强。它并未构造满足大共度假设的宿主反例。

FibreReadout.lean 中的 14 条定理直接导入主项目的 Audit.StepSurvey。重点看 Turaudit.Review.fixed_product、cuts、certify、clash 和 off_diagonal_example。它们位于原项目下游，主证书不依赖这些新定理。验证补充件不能替代验证完整主定理。

## 选择复跑方式

Linux x86_64，官方 Lean 4.36.0，Bash、coreutils、grep、awk、zstd。额外的 Python 工具使用 Python 3.10 或更新版本。先解压到新目录，进入含 README.md 的补充包根目录。

### 只查 14 条补充定理

    bash verify-fibres.sh

检查 SHA256SUMS、未压缩证明流、14 条定理的出现及三公理限制。Nanoda 检查 6,353 个常量，Lean 自身从空环境核对同一份流。无需主源码、mathlib 下载和本项目缓存。FibreCheck.lean 显示各定理类型及其公理。verification/statements.log 是源代码构建的结果。

### 回查主证明

另将 Irrational-Turan-Lean4-Certificate-v31.zip 解压。以下 CERT 表示包含 verify.sh 的目录。第一条检查六个主目标和全套证明，第二条核查引用路径。

    (cd "$CERT" && bash verify.sh)
    python3 trace_terms.py "$CERT" > trace-rerun.log
    cmp trace-rerun.log verification/trace-terms31.log

trace_terms.py 顺序读取原始导出，核对 8,583 个项目常量的 363,441 条直接引用。它再沿定理证明值搜索，跳过全称类型、绑定变量与局部定义的类型和投影类型标记，并排除父定理陈述中已有的子定理名称。从 Result.theorem_1_1 找到指定的全部 60 个目标。这一检查只说明在证明值中存在引用路径，不判断引理在逻辑上是否不可替代。主证明须另跑 verify.sh。verification/offline-zip31.log 来自实际解压后的主包。

### 从源码重建补充件

另把主包中的 Irrational-Turan-Lean4-Verified-v31-source.zip 解压。下文 SRC 表示具有 lakefile.toml 的主源码根目录。先按其 README.md 构建。OUT 是尚不存在的新目录，复核程序会创建它，核查产物与原文件分开。

    bash build-fibres.sh "$SRC" "$OUT"
    cmp "$OUT/statements.log" verification/statements.log
    cmp <(zstd -dc "$OUT/fibres.jsonl.zst") <(zstd -dc fibres.jsonl.zst)
    python3 check-revised.py "$SRC"

最后一条只检查报告中 34 段 Lean 引文与源码的对应，忽略空白并作 NFC 规范化。该检查不验证中文数学解释。随附报告源文件 Review-zh-v31r1.typ，可用 Typst 0.15.2 和源码开头所列字体排版。Library 可能重写 PDF 容器。verification/pdf31r-verify.log 和 pdf31r-links.log 记录本地版和 Library 版的页面、目录与链接核对。

## 固定版本和文件

* Lean 4.36.0　611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9
* mathlib　fc4f59e577feb1a4956671bc04ac18aaaf8cd842
* 证明主包 SHA-256　6230b0863ca110cbda853c2d082aec8ff3ebb652a37166b5937c9da0a103557a
* 主源码 ZIP SHA-256　d5b5f8582cf2be1e07b291af7d5a50db95519e3ad0e24b5d4dc549405031d3a5
* 主证明未压缩 SHA-256　a1f7bc33c7a8e254eb1885418d21833e3852e5ff4198909346e44fff56104f77
* 补充证明未压缩 SHA-256　647d2b0694ad7eb9b9df070457e216ac1a6eda25e616bddb25f1298948141284
* 主证书 Library ID　libfile_fde3_f-56ff17550d248191a655114cc37c8c5b_b330f75cfc688191ac1713f5e265a20c
* 源码 Library ID　libfile_fde3_f-c298a21725a08191b372683169b4e464_b330f75cfc688191ac1713f5e265a20c
* 报告修订版 Library ID　libfile_fde3_f-8f725784d5448191a22897bbca9dbc7c_b330f75cfc688191ac1713f5e265a20c

本补充件与报告由 AI 完成。版本与许可见 licenses/。软件核验只针对所列形式化陈述及证明。主定理的两处构造调整及和论文的对应范围见报告第 1、42–45 页。
