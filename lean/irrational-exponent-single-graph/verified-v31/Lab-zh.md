# 第二十二次复跑 · 模型的算术表和完整直线集

仅用 44 页英文讨论稿 An irrational Turán exponent for a single forbidden graph。新增 22 个模块、104 条 theorem，累计 686 个模块、2938 条 theorem。逐一检查 4585 个显式声明。Theorem 1.1 仍未无条件形式化。

## 模型存在性

LabBuilder.laboratory 对每个 k>0、j≥6 和 GoodPrime k p₀ (period k j) p 构造一张满足 §3 全部局部规则的实际表，底域为 Fₚ，外层算术域 L 的大小为 p^s，输入集大小为 p^(s−d)−1。这里 s=period k j，d=d j。把 j 限制在 6 以上只删去有限个 Pell 指标。

* LabSeed 至 LabOrder 使用 s∣p−1 和 Frobenius 的谱取得 g、z。显式使用共同元素 a、w 的投影读出 0 到 s−1 的编号。大特征保证数字打包单射，Pell 递推给出域内恒等式。
* LabCoordinates 至 LabInputs 从 z 的幂基和投影公式出发，按后 s−d 个坐标构造所有输入，除去零向量。首坐标为零和非零性共同保证输入不在固定域。检验所排除的低编号均有零投影。
* LabNormPoly、LabDerivative、LabEntries 在全部 s 个共轭上取乘积，允许输入位于真子域时的重复因子。两条指定的迹分式由导数除以 s 和减去 Z^s−c 得到。Box.trace_code 对三标签同时提供单射与每列的平方迹分离。LabLaws 装配 OrderLaw 和 RowLaw。
* LabPower 另证底域为 F_(p^r) 的情形。要求 r>0，p^r≡1 mod s，且 p>max(p₀,(sr)^10,B(sr)^2)，B=10(10000k)^2+10。标签的二次型在素域上使用绝对维数 sr。得到的表仍满足同一组局部规则。

## §4.3 至单张图

PlaneModel.Tower 在 L 之上取次数为素数 k 的扩域 K。每个 λ∉L 的迹坐标在截距上双射。PlaneSlots 的下标从零开始，0–4 为常数，5–11 为整行，12–117 为 106 个零，118 至 k−1 自由。PlaneLines 证明了直线恰有 (|K|−|L|)·|L|^(k−118)·|S| 条，并证明了读回和辨认引理。PlaneCatalogue 把所有选定点线及全部关联嵌入实际的普通二部图模型。

PlaneModel.Abundant Y p₀ 的精确含义为：每个高于阈值的素特征和每个合格的塔，存在仿射点集 D，满足 |L|^(2k−117)≤2|D|，且它的每个子集 P 都满足 Y(T,P)。由 d≥1 和底域大小至少 2，所需的点数至多为此下界。该条件一旦成立，Abundant.supply 和 Abundant.extended 即分别产生原素域和扩充底域的所有有限模型。该条件本身仍须由代数几何证明。

固定 Y 和检验预算 b 后，F=fixed hk Y b 是由整个模型类确定的一张普通图。Abundant.losses 给出每个 δ>0 的全阶数 Ω_δ(n^(α−δ))。Abundant.sharp 用 UniformWindow 给出 Ω(n^α)。Abundant.ordinary 用有定量误差的普通素数定理 Aux.OrdinaryPNT 和扩充底域给出同一结论。扩充路线适用于从一开始就包含这些模型的类，不能事后向已定的一张图添加测试模型。以上两个强解析输入均未在包内证明。

## 尚未闭合

PlaneModel.Ready.result 还需在同一 Y 下验证 Counting，即把 §5–6 的射影恢复、两层自同构和直线数上界装配在一起。选择 k 的顺序由 choose 明示，conditional 把统一的 Ready 和两种解析估计之一接到 PaperGoal。Ready 的存在、具体代数几何、强解析估计均保留为数学任务。
