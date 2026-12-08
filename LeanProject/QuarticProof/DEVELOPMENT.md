# 实现与维护索引

本目录的四次命题索引见 `README.md`，统一证明在 `AllCases.lean`，审计入口为
`Verified.lean`。第四节六个主入口位于项目根目录，位置和构建方式见 `../README.md`。

## 定义与几何

`../QuarticLiftRepair.lean` 定义原命题。`Geometry`、`LocalGeometry`、
`BodyGeometry`、`BodyContinuity`、`BodyBoundary` 证明真实凸包、重心坐标、交界一致性
和 frontier 边界条件。`FieldStructure` 与 `FieldBoundary` 提供基本面场、边场及
有限线性组合的通用闭包。

## 积分与仿射传输

`Integrals` 从真实积分建立线性性及有序四面体的三重积分桥。
`IntegralMonomials` 给出任意多项式的精确单项式积分公式；`IntegralAffine` 用
体积保持仿射换元覆盖各单元。矩阵及多项式数据都由 Lean 的环等式证明连接到
实际散度及积分定义。

`PolynomialTransform` 证明代换的链式法则和次数不增；`AffinePatch` 传输凸包与
frontier；`Piola` 与 `PiolaStatements` 传输散度、边迹、边界和真实积分。
`ReferenceTransforms` 给出内部坐标边与附录 A.4 所用的具体行列式为一的映射。

## 各构型

- `BodyFields` / `BodyOperators`：十二个提升端点场、四个面泡及补足交错矩方向的
  帽场。`BodyRepair` 证明任意零和矩修复；`BodyTheorem` 组装原存在性命题；
  `BodyCorrected` 证明 `U=L-R` 的性质。
- `InteriorCoordinateProof`：从体对角线构造传输到三个坐标轴方向。
- `InteriorFace*`：四星、交错相容空间、切向提升和零修复。
- `BoundaryZero` / `BoundaryDiagonal*`：附录 A.1、A.2。
- `BoundaryCoordinate*` / `IntegralBoundaryCoordinate*`：附录 A.3 的六单元区域、
  端点场、Y 修复场、全部边迹及实际矩。
- `BoundaryRidgeFields` / `RidgeMoment*` / `BoundaryRidgeTraces`：附录 A.4 的源提升、
  缓存恒等式、全部边迹和实际矩；`BoundaryRidgeRepair` 复用零和矩修复，
  `BoundaryRidgeGeometry` 与 `BoundaryRidgeProof` 完成指定旋转后的存在性证明。

## 维护注意

保留原命题的真实几何与积分定义，不把待证条件改成输入假设。
新增证明须通过 Lean 并审计最终定理的公理依赖。较重的有限枚举模块已经独立缓存，
新增辅助宜放在新模块中，以免反复重编译稳定依赖。

向量下标 2、3、4 常需 `Matrix.cons_val_two/three/four`；`BodyFields` 另提供
5 至 8 的简化规则。同时使用 `Fin.ext_iff` 与 `Fin.val_eq_zero_iff` 可能形成
简化循环，有限坐标计算中应排除后者。
