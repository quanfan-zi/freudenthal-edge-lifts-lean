# 辅助证明模块索引

六个主入口位于项目根目录：Lemma4_1.lean、Lemma4_2.lean、
Theorem4_3.lean、Section4_4.lean、Lemma4_5.lean、Theorem4_7.lean。
范围与构建方式见 `../README.md`。

## 数据与表示

- EdgeData：相容端点系数和次数受限的余项系数；k=4余项空间严格为零。
- Decomposition、HermiteUnique、HermiteSurjective：真实一元多项式、次数、取值、
  Hermite分解及完整多项式输入与模式数据之间的实线性等价。
- PolynomialOperators：把模式上的算子传输到所有合次数、两端为零的相容多项式，
  不假定输入预先提供某个分解。

## 场与高阶提升

- Fields、FieldsProduct：实际分片向量多项式、乘法、散度乘积法则、次数与几何闭包。
- ReferenceCases、ReferenceWeightData、ReferenceWeights、CaseWeights：七类明确参考
  几何及各自的一次目标坐标；包含全边向量值零与精确支撑等已证明条件。
- HigherLift：将四次A端点场乘以目标坐标的d+1次幂，再按余项系数求和。
  额外求导项在边上因原向量场为零而消失；各项次数为d+5，不超过k。
- PreliminaryLift、PreliminaryConsequences：组合四次核和高阶余项，并明确把全补丁
  积分总和转换为论文要求的初步支撑补丁积分总和。
- PiolaWeights：坐标权重、精确支撑及实际矩条件的仿射传输。

## 真实积分矩

WeightedMomentsReference、Arithmetic、IntegrationByParts 建立标准四面体上的
全指数单项式积分分部公式；Affine、Flux、PairData、Pair 将其传到实际四面体，
证明共享面上的两项贡献相消。PairData的字段均为纯几何与多项式恒等式，不含
待证积分矩或通量结论。

WeightedMomentsBodyGeometry、WeightedMomentsBodyPairs、ReferenceFacePairs、
ReferenceBoundaryPairs 提供全部明确几何实例。WeightedMomentKernel 提供线性闭包；
WeightedMomentsBody、ReferenceFaceWeightedMoments、ReferenceBoundaryWeightedMoments
组合全部端点模式。ReferenceMoments 汇总七类对任意坐标权重幂的实际总矩零和。

## 多米诺修复与最终算子

- DominoData：归一化两单元修复证书与精确覆盖初步补丁的链数据。
- DominoFieldCore、DominoDifferentiation、DominoRegularity：五次实际多项式场、
  显式求导、节点边上的散度零迹、拼接与外边界零条件。
- DominoMoments、DominoFields：由真实面矩和非零通量归一化得到单位矩传递。
- ReferenceDominoNodalData、ReferenceDominoDiagonalData、ReferenceDominoDirections、
  ReferenceDominoOrders：具体坐标条件、切向方向、非零通量和初步补丁单元排列。
- ReferenceDominoCertificates、ReferenceDominoChainAssembly、ReferenceDominoBases、
  ReferenceSingleDomino、DominoPiola、ReferenceDominoCases：
  七类参考构型的实际链证书；单单元情形取空链，两类仿射拷贝保持积分矩。
- DominoChain：前缀和线性修复与望远镜恒等式，对任意链长（包括零）成立。
- PolynomialMomentData、ChainPolynomialRepair、ReferencePolynomialRepair：把实际
  初步提升的积分矩送入链修复；高次修正仍支撑于初步补丁。
- PolynomialCorrection、ReferenceQuarticEdgeOperator：统一目标迹、其他边零迹、
  逐单元零矩与次数条件，并保留完整多项式输入。

## 维护

保持原多项式、几何和Lebesgue积分定义。主命题不得通过增加迹/矩假设或改变定义
来弱化。新增证明须实际构建并对最终定理执行#print axioms，接受的基础公理仅
propext、Classical.choice、Quot.sound。稳定模块已经独立缓存，新增辅助宜放新模块。
