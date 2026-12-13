# Oda's Conjecture for Smooth Lattice 3-Polytopes with a Common Normal Fan (Lean 4)

A **100% self-contained, zero-external-axiom** Lean 4 formalization proving the equal-normal-fan (ample–ample) case of Oda's multiplication question in dimensions 2 and 3.

## Papers

- **Main paper (formalized here)**: Ziyang Zhou, *Lattice points in Minkowski sums of smooth three-dimensional polytopes with a common normal fan* ([PDF](paper/Lattice_points_in_Minkowski_sums_of_smooth_3d_polytopes.pdf))
- **Related note**: Ziyang Zhou, *The discrete surface area conjecture via symmetric rounding* ([PDF](paper/Discrete_surface_area_conjecture_via_symmetric_rounding.pdf))

## Main Results

All theorems are proved in the `OdaSelf` namespace using **only** Lean's standard axioms (`[propext, Classical.choice, Quot.sound]`), with no `sorry`, `admit`, `axiom`, `native_decide`, or external classification results:

- **`OdaSelf.oda_2d_smooth`** ([`OdaSelf/Polygon2D.lean`](OdaSelf/Polygon2D.lean)):
  For any two full-dimensional smooth lattice polygons $A, B \subset \mathbb{R}^2$ sharing a common smooth 2D normal fan $\Gamma$,
  $$(A + B) \cap \mathbb{Z}^2 = (A \cap \mathbb{Z}^2) + (B \cap \mathbb{Z}^2).$$
- **`OdaSelf.oda_equal_smooth_normal_fan`** & **`OdaSelf.oda_equal_smooth_normal_fan_set_eq`** ([`OdaSelf/Main.lean`](OdaSelf/Main.lean)):
  For any two full-dimensional smooth lattice 3-polytopes $P, Q \subset \mathbb{R}^3$ sharing a common smooth 3D normal fan $\Sigma$,
  $$(P + Q) \cap \mathbb{Z}^3 = (P \cap \mathbb{Z}^3) + (Q \cap \mathbb{Z}^3).$$
- **`OdaSelf.oda_equal_smooth_normal_fan_list`** ([`OdaSelf/Main.lean`](OdaSelf/Main.lean)):
  Iteration to any nonempty finite family $P_0, \dots, P_n$ sharing the same smooth normal fan.
- **`OdaSelf.cayley_polytope_idp`** ([`OdaSelf/Main.lean`](OdaSelf/Main.lean)):
  The integer decomposition property (IDP) for the Cayley polytope $\operatorname{conv}((P, 0) \cup (Q, 1))$ of any such pair $P, Q$.

## Project Structure

| File | Role |
|---|---|
| `OdaSelf/Defs.lean` | Complete smooth 3D fans (`SmoothFan`), smooth lattice 3-polytopes (`SmoothPolytope`), inward edge bases, decomposition fibers, lattice boxes |
| `OdaSelf/LocalCriterion.lean` | Separation / local box-average subset criterion |
| `OdaSelf/BoxCovering.lean` | Log-determinant covering lemma (`box_average_covers`) for convexly weighted Minkowski averages of full-dimensional lattice boxes in arbitrary dimension $d$ |
| `OdaSelf/Corners.lean` | Wall-adjacency transfer (`adj_cone_data`) and ordinary-corner vs. incident unit-triangle dichotomy |
| `OdaSelf/Shear.lean` | Height-two witnesses and matching sheared unimodular box construction near unit triangular facets |
| `OdaSelf/Chart.lean` | Corner coordinates, integral interval/triangle allocation helpers |
| `OdaSelf/Triangle.lean` | Facet walls, unit-triangle sections, shallow ($d_u \le 1$) and parallel-cap splits |
| `OdaSelf/Elementary.lean` | Simplex and negative-slope triangular facet splits |
| `OdaSelf/Roof.lean` | Zero-slope triangular prism / roof splits |
| `OdaSelf/Levels.lean` | Tangency and height-one level bounds (`pair_le_two`) |
| `OdaSelf/Cube.lean` | Corner unit-cube obstruction analysis (`obstructed`) |
| `OdaSelf/Polygon2D.lean` | Self-contained 2D smooth fan/polygon formalization and `oda_2d_smooth` via 2D `BoxCovering` |
| `OdaSelf/LinkFan.lean` | 2D link fan construction (`linkFan`), smooth slice lifting, `depth_zero_split`, and `parallel_ends_split` |
| `OdaSelf/Thin.lean` | Width-1 facet elimination (`thin_facet`) |
| `OdaSelf/Main.lean` | Assembly of the main 3D theorem, set-equality form, finite-family iteration, and Cayley IDP |
| `OdaSelf.lean` | Root import file |

## Building and Verification

Requires Lean 4 (`leanprover/lean4:v4.36.0`) and Mathlib (`v4.36.0`).

```bash
lake exe cache get
lake build OdaSelf
```

To verify the axiom footprint of all main theorems:

```bash
lake env lean --stdin <<'EOF'
import OdaSelf
#print axioms OdaSelf.oda_2d_smooth
#print axioms OdaSelf.oda_equal_smooth_normal_fan
#print axioms OdaSelf.oda_equal_smooth_normal_fan_set_eq
#print axioms OdaSelf.oda_equal_smooth_normal_fan_list
#print axioms OdaSelf.cayley_polytope_idp
EOF
```

Expected output:

```text
'OdaSelf.oda_2d_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
'OdaSelf.oda_equal_smooth_normal_fan' depends on axioms: [propext, Classical.choice, Quot.sound]
'OdaSelf.oda_equal_smooth_normal_fan_set_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
'OdaSelf.oda_equal_smooth_normal_fan_list' depends on axioms: [propext, Classical.choice, Quot.sound]
'OdaSelf.cayley_polytope_idp' depends on axioms: [propext, Classical.choice, Quot.sound]
```
