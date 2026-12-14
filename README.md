# Oda's Conjecture for Smooth Lattice 3-Polytopes with a Common Normal Fan (Lean 4)

A **100% self-contained, zero-external-axiom** Lean 4 formalization of *Lattice points in Minkowski sums of smooth three-dimensional polytopes with a common normal fan* (dimensions 1, 2, and 3).

> **Chinese documentation**: [README_CN.md](README_CN.md)  
> **Versions**:
> - **`v2.0` (`main`, current)** — `CommonFan` namespace: aligned with the 7-page readable paper, adding the arbitrary-dimensional weighted zonotope covering theorem (`weighted_zonotope_covers`), general local criterion (`weighted_local_criterion`), real-height sections (`Sections` / `SectionFans`), unified `TwoPlanes` reduction, 1D case (`oda_interval`), concrete Cayley convex-hull IDP (`cayley_hull_idp`), ordinary dilate IDP (`smooth_polytope_idp`), and monomial-multiplication surjectivity (`monomial_multiplication_surjective`), with a built-in verification script ([`Verify.lean`](Verify.lean)).
> - **`v1.0` ([branch `v1-odaself`](https://github.com/LearnChtholly/oda-smooth-3d-lean/tree/v1-odaself) / [tag `v1.0`](https://github.com/LearnChtholly/oda-smooth-3d-lean/tree/v1.0))** — `OdaSelf` namespace: earlier self-contained formalization corresponding to the 6-page manuscript.

## Papers

- **Main paper (7-page version matching `CommonFan`)**: Ziyang Zhou, *Lattice points in Minkowski sums of smooth three-dimensional polytopes with a common normal fan* ([PDF](paper/Lattice_points_in_Minkowski_sums_of_smooth_3d_polytopes.pdf))
- **Related note**: Ziyang Zhou, *The discrete surface area conjecture via symmetric rounding* ([PDF](paper/Discrete_surface_area_conjecture_via_symmetric_rounding.pdf))

## Theorem Index (`CommonFan`, v2.0)

Every theorem below is verified by [`Verify.lean`](Verify.lean) (recorded in [`Axioms.txt`](Axioms.txt)) to depend **only** on Lean's three standard axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `admit`, `axiom`, `native_decide`, or external classification results:

| Paper | Lean Declaration(s) | Module(s) |
|---|---|---|
| Theorem 1 (1D & 2D) | `oda_interval`, `oda_2d_set_eq`, `oda_2d_smooth` | [`LowDimension.lean`](CommonFan/LowDimension.lean), [`Polygon2D.lean`](CommonFan/Polygon2D.lean) |
| Theorem 1 (3D) | `oda_equal_smooth_normal_fan`, `oda_equal_smooth_normal_fan_set_eq` | [`Main.lean`](CommonFan/Main.lean) |
| Theorem 2 (rank condition & greedy basis) | `RankCondition`, `RankCondition.greedy` | [`Rank.lean`](CommonFan/Rank.lean) |
| Determinant lower bound & perturbation | `Zonotope.block`, `Zonotope.approximate` | [`Determinant.lean`](CommonFan/Determinant.lean), [`Perturbation.lean`](CommonFan/Perturbation.lean) |
| Theorem 2 (arbitrary-dim weighted covering) | `weighted_zonotope_covers` | [`Zonotope.lean`](CommonFan/Zonotope.lean), [`Metric.lean`](CommonFan/Metric.lean) |
| Weighted averages & box-covering corollary | `rank_average`, `average_covers`, `box_average_covers` | [`BoxCovering.lean`](CommonFan/BoxCovering.lean) |
| Lemma 3 (arbitrary-dim local criterion) | `weighted_local_criterion` | [`WeightedLocal.lean`](CommonFan/WeightedLocal.lean) |
| Lemma 4 (section hull & Minkowski sum) | `Sections.slice_hull`, `Sections.slice_add` | [`Sections.lean`](CommonFan/Sections.lean) |
| Lemma 4 (integral slices & normal cones) | `Sections.integer_slice`, `Sections.normal_eq`, `Sections.normal_subset` | [`SectionFans.lean`](CommonFan/SectionFans.lean) |
| Lemma 5 (two parallel supporting planes) | `two_planes_split`, `smooth_slab_split`, `parallel_ends_split` | [`TwoPlanes.lean`](CommonFan/TwoPlanes.lean), [`LinkFan.lean`](CommonFan/LinkFan.lean) |
| Lemma 6 (corner unit cube obstruction) | `pair_le_two`, `Chart.obstructed` | [`Levels.lean`](CommonFan/Levels.lean), [`Cube.lean`](CommonFan/Cube.lean) |
| Lemma 7 (unit triangular facets & sheared box) | `Chart.Triangle.slope_pos`, `Chart.Triangle.shallow`, `matching_box_of_unit_triangle` | [`Triangle.lean`](CommonFan/Triangle.lean), [`Shear.lean`](CommonFan/Shear.lean) |
| Corollary 8 (finite families & layered Cayley) | `oda_equal_smooth_normal_fan_list`, `cayley_polytope_idp` | [`Main.lean`](CommonFan/Main.lean) |
| Corollary 8 (dilate IDP, Cayley hull IDP, monomial map) | `smooth_polytope_idp`, `cayley_hull_idp`, `monomial_multiplication_surjective` | [`Consequences.lean`](CommonFan/Consequences.lean) |

## Building and Verification

Requires Lean 4 (`leanprover/lean4:v4.36.0`) and Mathlib (`v4.36.0`, pinned in [`lean-toolchain`](lean-toolchain) and [`lake-manifest.json`](lake-manifest.json)).

```bash
lake exe cache get
lake build CommonFan
lake env lean Verify.lean
```

`lake env lean Verify.lean` checks `#print axioms` on all 20 headline theorems; expected output matches [`Axioms.txt`](Axioms.txt) (`[propext, Classical.choice, Quot.sound]` for every declaration).
