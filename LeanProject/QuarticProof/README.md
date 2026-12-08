# 四次提升与修复的 Lean 证明

第四节的六个主结论入口现位于项目根目录，见 `../README.md`；本目录保留四次构造的底层证明。

本目录证明正式论文 `formal thesis/thesis4.0/main.tex` 第四章及附录 A 的
四次局部提升和修复命题。原始定义保留在 `../QuarticLiftRepair.lean`；
证明使用其中实际的三维向量多项式、凸包区域、区域外边界、散度与 Lebesgue 积分。

统一导入：

```lean
import LeanProject.QuarticProof.Verified

#check LeanProject.Quartic.quarticLiftRepair_all_cases
#check LeanProject.Quartic.bodyDiagonalMomentRepair
#check LeanProject.Quartic.bodyCorrected_properties
```

`AllCases.lean` 的 `quarticLiftRepair_all_cases` 同时证明下列七条原规格：

| 构型 | 完整存在性定理 | 文件 |
| --- | --- | --- |
| 体对角线六星加双帽 | `bodyDiagonalQuartic` | `BodyTheorem.lean` |
| 内部坐标边 | `interiorCoordinate_proved` | `InteriorCoordinateProof.lean` |
| 内部面对角线四星 | `InteriorFace.interiorFace_proved` | `InteriorFaceProof.lean` |
| 附录 A.1：单四面体棱边 | `Boundary.singleRidge_proved` | `BoundaryZero.lean` |
| 附录 A.2：边界面对角线 | `Boundary.boundaryDiagonal_proved` | `BoundaryDiagonalProof.lean` |
| 附录 A.3：边界面内坐标边 | `Boundary.boundaryCoordinate_proved` | `BoundaryCoordinateProof.lean` |
| 附录 A.4：双四面体棱边 | `Boundary.doubleRidge_proved` | `BoundaryRidgeProof.lean` |

表中名称都在 `LeanProject.Quartic` 命名空间内。每个存在性定理给出实际线性映射
`L`、`R`，并证明次数不超过四、单元交界处一致、外边界为零、提升的初始支撑、
目标边散度迹、其他边散度迹，以及逐单元积分矩匹配。

另有两个较强结果：

- `bodyDiagonalMomentRepair`（`BodyTheorem.lean`）：任意六维零和矩均能被零边迹
  修复场实现，两个帽单元的矩为零。
- `bodyCorrected_properties`（`BodyCorrected.lean`）：`U = L - R` 保留给定目标边迹，
  其他边迹为零，且全部八个单元的实际积分矩均为零。

`InteriorCoordinateProof.lean` 还证明三个坐标轴方向的构造，以及任意体积保持仿射
同构下的传输。

在 `LeanProject` 项目目录中运行：

```powershell
lake build
```

工具链固定为 Lean 4.30.0、Mathlib v4.30.0。`Verified.lean` 对最终定理逐一执行
`#print axioms`；依赖仅为 `propext`、`Classical.choice`、`Quot.sound`。
证明源码没有 `sorry`、`admit`、新增公理或 `native_decide`。
