# 第四节的 Lean 形式化

本项目固定使用 Lean 4.30.0、Mathlib v4.30.0。
六个主结论文件直接位于本目录，对应所形式化论文的第四节：

| 文件 | 主定理 | 内容 |
| --- | --- | --- |
| `Lemma4_1.lean` | `LeanProject.lemma4_1` | 七类构型的四次初步提升；输入为完整的相容三次端点零多项式空间 |
| `Lemma4_2.lean` | `LeanProject.lemma4_2` | 任意 `k ≥ 5` 的高阶提升，散度目标边迹为 `beta*r`，精确边星支撑 |
| `Theorem4_3.lean` | `LeanProject.theorem4_3` | 任意 `k ≥ 4` 的初步提升，全部边迹及初步补丁真实积分矩总和为零 |
| `Section4_4.lean` | `LeanProject.section4_4`、`LeanProject.section4_4_corrected` | 四次矩修复及七类构型上 `U=L-R` 的目标边迹与逐单元零矩 |
| `Lemma4_5.lean` | `LeanProject.lemma4_5` | 任意 `k ≥ 5` 的五次多米诺矩修复，保留初步支撑且所有边散度迹为零 |
| `Theorem4_7.lean` | `LeanProject.theorem4_7` | 七类构型、任意 `k ≥ 4` 的修正局部算子：目标边迹正确、其他边迹为零、每个单元的真实积分矩为零 |

这里采用用户约定的**代数与局部几何版本**。算子是实际的实线性映射，输出是三维
笛卡尔向量多项式。已证明次数、单元交界一致性、零外边界、支撑、所有要求的散度
边迹及真实 Lebesgue 积分条件。范数估计和将这些分片场识别为抽象 Sobolev 空间
成员的桥接不属于这些入口的陈述；Section4_4 汇入修复主构造，不含原文 Remark4.6
对整个精确六星空间的秩亏断言。

## 多米诺修复与最终局部算子

`Lemma4_5` 的修复场次数始终不超过五，与输入多项式次数无关。每个相邻单元对的
场均由实际节点多项式构造，归一化后的真实积分矩为 `e_K-e_L`；归一化系数来自
已证明的三角面矩 `1/1260`，并逐一验证方向切向条件和通量非零。
链上的前缀和计算给出 `chainRepair`。更强的入口
`lemma4_5_moment_right_inverse` 证明任意支撑于初步补丁的零和矩向量都可修复，
并不只覆盖初步提升所产生的矩。

`Theorem4_7` 将 `k=4` 的已证四次修复与 `k≥5` 的五次修复合并。输入仍是完整
`AdmissiblePolynomials k S`，结论中的积分是实际 Lebesgue 积分。
`theorem4_7_high_degree_support` 另给出高次修正场仍支撑于初步补丁的性质。
范数估计不在本次形式化范围内；函数值拼接与外边界零条件已包含在输出规格中。

## 完整多项式输入

`AdmissiblePolynomials k S` 由系数位于相容空间 `S`、次数小于 `k`、两端取值为零
的真正多项式组成。`edgePolynomialEquiv` 证明它与“四次核系数 + beta 余项系数”
之间存在实线性等价，并给出唯一分解。主定理没有把待证的场迹或矩条件加入输入假设。

`Lemma4_2` 的余项空间系数支持满足 `d < k-4`，对应次数不超过 `k-5`；文件还提供
`lemma4_2_input_degree` 和 `lemma4_2_target`，把输入与真实一元多项式及其取值连接。

## 七类参考构型

`ReferenceGeometry` 包含体对角线、内部坐标边、内部面对角线、单四面体棱边、
边界面对角线、边界面内坐标边及双四面体棱边。顶点、目标边、相容空间和初步支撑
均由明确数据指定。

- `QuarticLiftRepair.lean`：原始几何、多项式、散度、积分及四次规格定义。
- `QuarticProof/`：原有七类四次构造及实际几何、边迹、矩修复证明。
- `AlgebraicProof/`：任意次数数据、Hermite 分解、高阶提升、积分分部、共享面抵消
  及主命题所需的通用证明。
- `lean-toolchain`：固定 Lean 工具链版本；工具链与 `.lake` 缓存不纳入仓库。

## 构建与审计

在本目录运行：

```powershell
lake build
```

也可以分别构建入口，例如：

```powershell
lake build LeanProject.Lemma4_1 LeanProject.Lemma4_2 LeanProject.Theorem4_3 LeanProject.Section4_4
lake build LeanProject.Lemma4_5 LeanProject.Theorem4_7
```

各主文件末尾均有 `#print axioms`。最终定理仅依赖 `propext`、`Classical.choice`、
`Quot.sound`，没有 `sorry`、`admit`、项目公理或 `native_decide`。
`lakefile.lean` 的 `srcDir := ".."` 使当前扁平文件结构继续使用 `LeanProject.*` 模块名；
默认目标包含六个主入口和辅助证明。
