# 共同光滑法扇的格点分解

本工程对应《Lattice points in Minkowski sums of smooth three-dimensional polytopes with a common normal fan》的七页可读版。入口为 [CommonFan.lean](CommonFan.lean)，命名空间为 `CommonFan`。使用 Lean 4.36.0 与 Mathlib v4.36.0，版本与提交见 `lean-toolchain` 和 `lake-manifest.json`。

## 编译和检查

已有依赖缓存时，在工程根目录执行以下命令。

```powershell
lake build CommonFan
lake env lean Verify.lean
```

在新机器上解压源码包后，先运行 `lake exe cache get` 获取 Mathlib 缓存。源码包不含 `.lake`、本地目录联接或旧工程的编译产物。工程只导入 Mathlib 和本目录的 CommonFan 模块。

[Verify.lean](Verify.lean) 使用 `#print axioms` 检查 20 个定理。标准公理为 `propext`、`Classical.choice`、`Quot.sound`。任何额外的公理名都应检查。

## 定理索引

| 论文 | Lean 声明 | 文件 |
|---|---|---|
| 定理 1 一维与二维 | `oda_interval`、`oda_2d_set_eq`、`oda_2d_smooth` | [LowDimension](CommonFan/LowDimension.lean)、[Polygon2D](CommonFan/Polygon2D.lean) |
| 定理 1 三维 | `oda_equal_smooth_normal_fan`、`oda_equal_smooth_normal_fan_set_eq` | [Main](CommonFan/Main.lean) |
| 定理 2 的秩条件与贪心基 | `RankCondition`、`RankCondition.greedy` | [Rank](CommonFan/Rank.lean) |
| 行列式下界与单坐标扰动 | `Zonotope.block`、`Zonotope.approximate` | [Determinant](CommonFan/Determinant.lean)、[Perturbation](CommonFan/Perturbation.lean) |
| 定理 2 任意维加权覆盖 | `weighted_zonotope_covers` | [Zonotope](CommonFan/Zonotope.lean)、[Metric](CommonFan/Metric.lean) |
| 加权平均及格盒特例 | `rank_average`、`average_covers`、`box_average_covers` | [BoxCovering](CommonFan/BoxCovering.lean) |
| 引理 3 任意维局部判据 | `weighted_local_criterion` | [WeightedLocal](CommonFan/WeightedLocal.lean) |
| 引理 4 截面公式 (2)、(3) | `Sections.slice_hull`、`Sections.slice_add` | [Sections](CommonFan/Sections.lean) |
| 引理 4 整数高度和法锥 | `Sections.integer_slice`、`Sections.normal_eq`、`Sections.normal_subset` | [SectionFans](CommonFan/SectionFans.lean) |
| 引理 5 两个平行支撑平面 | `two_planes_split`、`smooth_slab_split`、`parallel_ends_split` | [TwoPlanes](CommonFan/TwoPlanes.lean)、[LinkFan](CommonFan/LinkFan.lean) |
| 引理 6 角立方体 | `pair_le_two`、`Chart.obstructed` | [Levels](CommonFan/Levels.lean)、[Cube](CommonFan/Cube.lean) |
| 引理 7 三角面与斜盒 | `Chart.Triangle.slope_pos`、`Chart.Triangle.shallow`、`matching_box_of_unit_triangle` | [Triangle](CommonFan/Triangle.lean)、[Shear](CommonFan/Shear.lean) |
| 推论 8 有限族与 Cayley 格点分层 | `oda_equal_smooth_normal_fan_list`、`cayley_polytope_idp` | [Main](CommonFan/Main.lean) |
| 推论 8 普通倍体、Cayley 凸包和单项式乘法 | `smooth_polytope_idp`、`cayley_hull_idp`、`monomial_multiplication_surjective` | [Consequences](CommonFan/Consequences.lean) |

## 表述与证明细节

- 三维对象在 [Defs](CommonFan/Defs.lean) 中按完整光滑法扇、支撑数和对应顶点编码。扇数据包括幺模性、完备性和相邻锥的墙关系。二维使用相应的二维对象，一维使用整数端点区间。三维主定理的假设不含外部分类结果、内格点存在性或平面分解定理。
- 定理 2 对任意有限指标类型成立，容许重复向量及零权重。贪心选择以余维递归，每步扣除剩余指标的最小代价。使用对数变量和扰动因子 `1/(1+δ)`，得到上界 `(wᵢ+δ)(1+δ)` 后取极限。三维证明经 `weighted_local_criterion` 实际调用该定理。
- 引理 4 用三维环境空间中的法锥表示截面法扇，允许端点截面降维。引理 5 先在对应面上分解边界目标。顶面退化时，内部目标离顶部至少两个格距，可以把两个高度都选在各自顶部以下，直接调用光滑截面的二维分解。因此避免了另列多边形与线段的混合分配。
- 引理 6 在角坐标中用切锥不等式得到两条坐标和上界，再用中点排除中间高度的顶点。引理 7 的证明直接验证构造斜盒所需的格点。
- 推论 8 的几何部分使用论文给出的单项式描述。给定按格点标号的单项式和目标空间的单项式基，证明满足指数相加规则的张量积线性映射满射。没有在 Lean 内另行构造环面簇、线丛，以及它们与格多面体的对应。

部分底层格点、二维扇及斜盒代码沿用工作区中已自包含的 R160 工程。新工程含所需源码，采用独立命名空间和构建目录。
