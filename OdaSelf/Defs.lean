/-
  OdaSelf/Defs.lean
  Core definitions for R160 ("Lattice points in sums of three-polytopes with a common smooth normal fan"):
  - Lattice M = Fin 3 → ℤ embedded in M_ℝ = Fin 3 → ℝ, dual N = Fin 3 → ℤ
  - Complete smooth 3D fan Σ (`SmoothFan`) with codimension-1 wall adjacency (`adj`)
  - Explicit unimodular inward edge steps `edgeStep σ j`
  - Full-dimensional lattice 3-polytope with normal fan Σ (`SmoothPolytope Σ`)
  - Decomposition fiber K_z = P ∩ (z - Q), facet slacks d_u(z), and facet depth
-/
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Convex.Hull

noncomputable section

open scoped BigOperators Pointwise Matrix

namespace OdaSelf

/-- Embed an integer lattice vector in `ℤ^d` into `ℝ^d`. -/
def toReal {d : ℕ} (v : Fin d → ℤ) : Fin d → ℝ := fun k => (v k : ℝ)

@[simp] lemma toReal_add {d : ℕ} (u v : Fin d → ℤ) :
    toReal (u + v) = toReal u + toReal v := by
  ext k; simp [toReal]

@[simp] lemma toReal_sub {d : ℕ} (u v : Fin d → ℤ) :
    toReal (u - v) = toReal u - toReal v := by
  ext k; simp [toReal]

@[simp] lemma toReal_neg {d : ℕ} (u : Fin d → ℤ) :
    toReal (-u) = -toReal u := by
  ext k; simp [toReal]

@[simp] lemma toReal_zero {d : ℕ} : toReal (0 : Fin d → ℤ) = 0 := by
  ext k; simp [toReal]

@[simp] lemma toReal_smul {d : ℕ} (c : ℤ) (v : Fin d → ℤ) :
    toReal (c • v) = (c : ℝ) • toReal v := by
  ext k; simp [toReal]

lemma toReal_injective {d : ℕ} : Function.Injective (@toReal d) := by
  intro u v h
  ext k
  exact Int.cast_injective (congrFun h k)

/-- Standard Euclidean/duality pairing on `ℝ^d`. -/
def pairing {d : ℕ} (u x : Fin d → ℝ) : ℝ := ∑ k : Fin d, u k * x k

/-- Integer pairing on `ℤ^d`. -/
def intPairing {d : ℕ} (u x : Fin d → ℤ) : ℤ := ∑ k : Fin d, u k * x k

lemma pairing_toReal {d : ℕ} (u x : Fin d → ℤ) :
    pairing (toReal u) (toReal x) = (intPairing u x : ℝ) := by
  simp [pairing, intPairing, toReal]

lemma pairing_add_right {d : ℕ} (u x y : Fin d → ℝ) :
    pairing u (x + y) = pairing u x + pairing u y := by
  simp [pairing, mul_add, Finset.sum_add_distrib]

lemma pairing_sub_right {d : ℕ} (u x y : Fin d → ℝ) :
    pairing u (x - y) = pairing u x - pairing u y := by
  simp [pairing, mul_sub, Finset.sum_sub_distrib]

lemma pairing_neg_right {d : ℕ} (u x : Fin d → ℝ) :
    pairing u (-x) = -pairing u x := by
  simp [pairing, Finset.sum_neg_distrib]

lemma pairing_add_left {d : ℕ} (u v x : Fin d → ℝ) :
    pairing (u + v) x = pairing u x + pairing v x := by
  simp [pairing, add_mul, Finset.sum_add_distrib]

lemma pairing_smul_left {d : ℕ} (c : ℝ) (u x : Fin d → ℝ) :
    pairing (c • u) x = c * pairing u x := by
  simp [pairing, Finset.mul_sum, mul_assoc]

lemma pairing_smul_right {d : ℕ} (c : ℝ) (u x : Fin d → ℝ) :
    pairing u (c • x) = c * pairing u x := by
  simp [pairing, Finset.mul_sum, mul_left_comm]

lemma pairing_sum_left {d : ℕ} {ι : Type*} (s : Finset ι) (f : ι → Fin d → ℝ) (x : Fin d → ℝ) :
    pairing (∑ i ∈ s, f i) x = ∑ i ∈ s, pairing (f i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, pairing_add_left, ih, Finset.sum_insert ha]

lemma pairing_sum_right {d : ℕ} {ι : Type*} (s : Finset ι) (u : Fin d → ℝ) (f : ι → Fin d → ℝ) :
    pairing u (∑ i ∈ s, f i) = ∑ i ∈ s, pairing u (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [pairing]
  | insert a s ha ih =>
      rw [Finset.sum_insert ha, pairing_add_right, ih, Finset.sum_insert ha]

lemma intPairing_add_right {d : ℕ} (u x y : Fin d → ℤ) :
    intPairing u (x + y) = intPairing u x + intPairing u y := by
  simp [intPairing, mul_add, Finset.sum_add_distrib]

lemma intPairing_sub_right {d : ℕ} (u x y : Fin d → ℤ) :
    intPairing u (x - y) = intPairing u x - intPairing u y := by
  simp [intPairing, mul_sub, Finset.sum_sub_distrib]

lemma intPairing_smul_right {d : ℕ} (c : ℤ) (u x : Fin d → ℤ) :
    intPairing u (c • x) = c * intPairing u x := by
  simp [intPairing, Finset.mul_sum, mul_left_comm]

/-- A vector `u ∈ ℤ^3` is primitive if its entries have gcd 1. -/
def IsPrimitive3 (u : Fin 3 → ℤ) : Prop :=
  Int.gcd (u 0) (Int.gcd (u 1) (u 2)) = 1

/-- Unimodular integer inverse of a `3×3` matrix `A` with `|det A| = 1`,
    defined explicitly as `(det A) • adjugate A`. -/
def unimodInv3 (A : Matrix (Fin 3) (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  A.det • A.adjugate

lemma mul_unimodInv3 {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : |A.det| = 1) :
    A * unimodInv3 A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  calc A * unimodInv3 A = A.det • (A * A.adjugate) := by rw [unimodInv3, mul_smul_comm]
    _ = A.det • (A.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)) := by rw [Matrix.mul_adjugate]
    _ = (A.det * A.det) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by rw [smul_smul]
    _ = 1 := by rw [hsq, one_smul]

lemma unimodInv3_mul {A : Matrix (Fin 3) (Fin 3) ℤ} (hdet : |A.det| = 1) :
    unimodInv3 A * A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  calc unimodInv3 A * A = A.det • (A.adjugate * A) := by rw [unimodInv3, smul_mul_assoc]
    _ = A.det • (A.det • (1 : Matrix (Fin 3) (Fin 3) ℤ)) := by rw [Matrix.adjugate_mul]
    _ = (A.det * A.det) • (1 : Matrix (Fin 3) (Fin 3) ℤ) := by rw [smul_smul]
    _ = 1 := by rw [hsq, one_smul]

/-- A complete smooth 3-dimensional fan `Σ` in `N_ℝ ≃ ℝ^3`. -/
structure SmoothFan where
  RayIdx : Type
  ConeIdx : Type
  [rayFintype : Fintype RayIdx]
  [coneFintype : Fintype ConeIdx]
  [rayDecEq : DecidableEq RayIdx]
  [coneDecEq : DecidableEq ConeIdx]
  [coneNonempty : Nonempty ConeIdx]
  ray : RayIdx → (Fin 3 → ℤ)
  ray_primitive : ∀ i, IsPrimitive3 (ray i)
  coneRays : ConeIdx → Fin 3 → RayIdx
  cone_unimod : ∀ σ, |(Matrix.of (fun j k => ray (coneRays σ j) k)).det| = 1
  complete : ∀ w : Fin 3 → ℝ, ∃ σ : ConeIdx, ∃ c : Fin 3 → ℝ,
    (∀ j, 0 ≤ c j) ∧ w = ∑ j : Fin 3, c j • toReal (ray (coneRays σ j))
  ray_in_cone : ∀ i : RayIdx, ∃ σ : ConeIdx, ∃ j : Fin 3, coneRays σ j = i
  /-- Codimension-1 wall adjacency: `adj σ j` is the maximal cone across the 2-face opposite ray `j`. -/
  adj : ConeIdx → Fin 3 → ConeIdx
  adj_shares : ∀ σ j (l : Fin 3), l ≠ j → ∃ m : Fin 3, coneRays (adj σ j) m = coneRays σ l
  adj_not_mem : ∀ σ j (m : Fin 3), coneRays (adj σ j) m ≠ coneRays σ j
  adj_opp_pairing : ∀ σ j, ∃ opp : Fin 3,
    (∀ l, coneRays σ l ≠ coneRays (adj σ j) opp) ∧
    intPairing (ray (coneRays (adj σ j) opp))
      (fun k => -(unimodInv3 (Matrix.of (fun a b => ray (coneRays σ a) b)) k j)) = 1

attribute [instance] SmoothFan.rayFintype SmoothFan.coneFintype
  SmoothFan.rayDecEq SmoothFan.coneDecEq SmoothFan.coneNonempty

namespace SmoothFan

/-- The `3×3` unimodular matrix whose rows are the 3 rays of maximal cone `σ`. -/
def coneMatrix (F : SmoothFan) (σ : F.ConeIdx) : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of (fun j k => F.ray (F.coneRays σ j) k)

/-- Primitive inward edge step `e_{σ, j} ∈ M = ℤ^3` at maximal cone `σ` opposite ray `j`,
    satisfying `⟨u_{σ, l}, e_{σ, j}⟩ = -δ_{lj}`. -/
def edgeStep (F : SmoothFan) (σ : F.ConeIdx) (j : Fin 3) : Fin 3 → ℤ :=
  fun k => -(unimodInv3 (F.coneMatrix σ) k j)

lemma intPairing_coneRay_edgeStep (F : SmoothFan) (σ : F.ConeIdx) (l j : Fin 3) :
    intPairing (F.ray (F.coneRays σ l)) (F.edgeStep σ j) = if l = j then -1 else 0 := by
  have hmul := mul_unimodInv3 (F.cone_unimod σ)
  have hentry := congrFun (congrFun hmul l) j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at hentry
  dsimp [intPairing, edgeStep]
  have hneg : ∑ k : Fin 3, F.ray (F.coneRays σ l) k * -(unimodInv3 (F.coneMatrix σ) k j)
      = -(∑ k : Fin 3, F.ray (F.coneRays σ l) k * unimodInv3 (F.coneMatrix σ) k j) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  rw [hneg]
  change -(∑ k : Fin 3, (F.coneMatrix σ) l k * unimodInv3 (F.coneMatrix σ) k j) = _
  have hentry' : ∑ k : Fin 3, F.coneMatrix σ l k * unimodInv3 (F.coneMatrix σ) k j
      = if l = j then 1 else 0 := by
    simpa [coneMatrix] using hentry
  rw [hentry']
  split_ifs <;> norm_num

/-- Every `x ∈ ℤ^3` expands uniquely in the unimodular edge basis `(e_{σ, 0}, e_{σ, 1}, e_{σ, 2})`
    with coefficients `-⟨u_{σ, j}, x⟩`. -/
lemma expand_in_edgeBasis (F : SmoothFan) (σ : F.ConeIdx) (x : Fin 3 → ℤ) :
    x = ∑ j : Fin 3, (-intPairing (F.ray (F.coneRays σ j)) x) • F.edgeStep σ j := by
  have hmul := unimodInv3_mul (F.cone_unimod σ)
  ext k
  have hk := congrFun (congrFun hmul k)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeStep, intPairing]
  have h1 : ∑ j : Fin 3, -(∑ m : Fin 3, F.ray (F.coneRays σ j) m * x m) *
      -(unimodInv3 (F.coneMatrix σ) k j)
      = ∑ m : Fin 3, (∑ j : Fin 3, unimodInv3 (F.coneMatrix σ) k j * F.coneMatrix σ j m) * x m := by
    simp only [neg_mul, mul_neg, neg_neg, Finset.sum_mul, coneMatrix, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ∀ m : Fin 3,
      ∑ j : Fin 3, unimodInv3 (F.coneMatrix σ) k j * F.coneMatrix σ j m
        = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    simpa [coneMatrix, Matrix.mul_apply, Matrix.one_apply] using hm
  simp [h2]

/-- The matrix whose rows are the three inward edge steps `e_{σ, j}` is unimodular (`|det| = 1`). -/
lemma edgeBasis_unimod (F : SmoothFan) (σ : F.ConeIdx) :
    |(Matrix.of (fun j k => F.edgeStep σ j k)).det| = 1 := by
  have hmat : Matrix.of (fun j k => F.edgeStep σ j k) = -(unimodInv3 (F.coneMatrix σ))ᵀ := by
    ext j k; simp [edgeStep]
  rw [hmat, Matrix.det_neg, Matrix.det_transpose]
  have hdet1 : |(F.coneMatrix σ).det| = 1 := F.cone_unimod σ
  have hmul : F.coneMatrix σ * unimodInv3 (F.coneMatrix σ) = 1 := mul_unimodInv3 hdet1
  have hdet_mul : (F.coneMatrix σ).det * (unimodInv3 (F.coneMatrix σ)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have habs_mul : |(F.coneMatrix σ).det| * |(unimodInv3 (F.coneMatrix σ)).det| = 1 := by
    rw [← abs_mul, hdet_mul]; norm_num
  rw [hdet1, one_mul] at habs_mul
  simp [habs_mul]

end SmoothFan

/-- A full-dimensional lattice 3-polytope whose normal fan coincides with `Σ`. -/
structure SmoothPolytope (F : SmoothFan) where
  h : F.RayIdx → ℤ
  vertex : F.ConeIdx → (Fin 3 → ℤ)
  vertex_le : ∀ σ i, intPairing (F.ray i) (vertex σ) ≤ h i
  vertex_tight : ∀ σ (j : Fin 3),
    intPairing (F.ray (F.coneRays σ j)) (vertex σ) = h (F.coneRays σ j)
  vertex_strict : ∀ σ i, (∀ j : Fin 3, F.coneRays σ j ≠ i) →
    intPairing (F.ray i) (vertex σ) < h i

namespace SmoothPolytope

variable {F : SmoothFan}

/-- The underlying real convex polytope `P ⊂ M_ℝ`. -/
def toSet (P : SmoothPolytope F) : Set (Fin 3 → ℝ) :=
  {x | ∀ i : F.RayIdx, pairing (toReal (F.ray i)) x ≤ (P.h i : ℝ)}

lemma vertex_mem (P : SmoothPolytope F) (σ : F.ConeIdx) :
    toReal (P.vertex σ) ∈ P.toSet := by
  intro i
  rw [pairing_toReal]
  exact_mod_cast P.vertex_le σ i

lemma convex_toSet (P : SmoothPolytope F) : Convex ℝ P.toSet := by
  intro x hx y hy a b ha hb hab i
  have h1 : pairing (toReal (F.ray i)) (a • x + b • y)
      = a * pairing (toReal (F.ray i)) x + b * pairing (toReal (F.ray i)) y := by
    rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
  rw [h1]
  have hx' := hx i
  have hy' := hy i
  have ha' := mul_le_mul_of_nonneg_left hx' ha
  have hb' := mul_le_mul_of_nonneg_left hy' hb
  calc a * pairing (toReal (F.ray i)) x + b * pairing (toReal (F.ray i)) y
      ≤ a * (P.h i : ℝ) + b * (P.h i : ℝ) := add_le_add ha' hb'
    _ = (a + b) * (P.h i : ℝ) := (add_mul a b _).symm
    _ = (P.h i : ℝ) := by rw [hab, one_mul]

/-- Positive integer length of the edge of `P` leaving `p_σ` along `edgeStep σ j`. -/
def edgeLength (P : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3) : ℤ :=
  P.h (F.coneRays σ j) - intPairing (F.ray (F.coneRays σ j)) (P.vertex (F.adj σ j))

lemma edgeLength_pos (P : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3) :
    1 ≤ P.edgeLength σ j := by
  have hlt := P.vertex_strict (F.adj σ j) (F.coneRays σ j) (F.adj_not_mem σ j)
  dsimp [edgeLength]
  omega

/-- Adjacent vertex relation: `p_{adj σ j} = p_σ + ℓ • e_{σ, j}` with `ℓ = edgeLength P σ j ≥ 1`. -/
lemma vertex_adj_eq (P : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3) :
    P.vertex (F.adj σ j) = P.vertex σ + P.edgeLength σ j • F.edgeStep σ j := by
  have hdiff := F.expand_in_edgeBasis σ (P.vertex (F.adj σ j) - P.vertex σ)
  have hcoeff : ∀ l : Fin 3,
      -intPairing (F.ray (F.coneRays σ l)) (P.vertex (F.adj σ j) - P.vertex σ)
        = if l = j then P.edgeLength σ j else 0 := by
    intro l
    rw [intPairing_sub_right, P.vertex_tight σ l]
    by_cases hlj : l = j
    · subst hlj; simp [edgeLength]
    · simp only [ite_eq_right hlj]
      obtain ⟨m, hm⟩ := F.adj_shares σ j l hlj
      rw [← hm, P.vertex_tight (F.adj σ j) m, hm]
      ring
  have hsum : P.vertex (F.adj σ j) - P.vertex σ = P.edgeLength σ j • F.edgeStep σ j := by
    rw [hdiff]
    simp [hcoeff]
  exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hsum)

/-- The first lattice step `p_σ + e_{σ, j}` along any leaving edge belongs to `P`. -/
lemma first_step_mem (P : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3) :
    toReal (P.vertex σ + F.edgeStep σ j) ∈ P.toSet := by
  have hlen := P.edgeLength_pos σ j
  have hlen_r : (1 : ℝ) ≤ (P.edgeLength σ j : ℝ) := by exact_mod_cast hlen
  have hpos : (0 : ℝ) < (P.edgeLength σ j : ℝ) := by linarith
  have hcomb : toReal (P.vertex σ + F.edgeStep σ j)
      = (1 - (P.edgeLength σ j : ℝ)⁻¹) • toReal (P.vertex σ)
        + (P.edgeLength σ j : ℝ)⁻¹ • toReal (P.vertex (F.adj σ j)) := by
    rw [P.vertex_adj_eq σ j, toReal_add, toReal_add, toReal_smul]
    ext k
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : (P.edgeLength σ j : ℝ) ≠ 0 := ne_of_gt hpos
    field_simp [hne]
    ring
  rw [hcomb]
  have ha : 0 ≤ 1 - (P.edgeLength σ j : ℝ)⁻¹ := by
    have : (P.edgeLength σ j : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hlen_r
    linarith
  have hb : 0 ≤ (P.edgeLength σ j : ℝ)⁻¹ := inv_nonneg.mpr (le_of_lt hpos)
  exact P.convex_toSet (P.vertex_mem σ) (P.vertex_mem (F.adj σ j)) ha hb (by ring)

/-- Minkowski sum of two smooth polytopes sharing the same fan `Σ`. -/
def add (P Q : SmoothPolytope F) : SmoothPolytope F where
  h i := P.h i + Q.h i
  vertex σ := P.vertex σ + Q.vertex σ
  vertex_le σ i := by
    rw [intPairing_add_right]
    exact add_le_add (P.vertex_le σ i) (Q.vertex_le σ i)
  vertex_tight σ j := by
    rw [intPairing_add_right, P.vertex_tight σ j, Q.vertex_tight σ j]
  vertex_strict σ i hi := by
    rw [intPairing_add_right]
    exact add_lt_add (P.vertex_strict σ i hi) (Q.vertex_strict σ i hi)

/-- Exposed face `P^u` in the direction of ray `i`. -/
def exposedFace (P : SmoothPolytope F) (i : F.RayIdx) : Set (Fin 3 → ℝ) :=
  {x ∈ P.toSet | pairing (toReal (F.ray i)) x = (P.h i : ℝ)}

/-- A lattice point `x` lies in the strict interior of `P`. -/
def HasInteriorLatticePoint (P : SmoothPolytope F) : Prop :=
  ∃ m : Fin 3 → ℤ, ∀ i : F.RayIdx, intPairing (F.ray i) m < P.h i

end SmoothPolytope

/-- The decomposition fiber `K_z = P ∩ (z - Q)` for target `z ∈ M_ℝ`. -/
def fiber {F : SmoothFan} (P Q : SmoothPolytope F) (z : Fin 3 → ℝ) : Set (Fin 3 → ℝ) :=
  {x | x ∈ P.toSet ∧ z - x ∈ Q.toSet}

/-- Facet slack `d_u(z) = h_P(u) + h_Q(u) - u(z)`. -/
def slack {F : SmoothFan} (P Q : SmoothPolytope F) (i : F.RayIdx) (z : Fin 3 → ℝ) : ℝ :=
  (P.h i : ℝ) + (Q.h i : ℝ) - pairing (toReal (F.ray i)) z

/-- Target `z` has facet depth at least `k` (i.e. `d_u(z) ≥ k` for every ray `u`). -/
def HasDepthAtLeast {F : SmoothFan} (P Q : SmoothPolytope F) (z : Fin 3 → ℝ) (k : ℝ) : Prop :=
  ∀ i : F.RayIdx, k ≤ slack P Q i z

/-- A lattice box `∑_{j=1}^d [0, v_j]` generated by `d` vectors in `ℤ^d`. -/
def latticeBox {d : ℕ} (v : Fin d → Fin d → ℤ) : Set (Fin d → ℝ) :=
  {x | ∃ c : Fin d → ℝ, (∀ j, 0 ≤ c j ∧ c j ≤ 1) ∧ x = ∑ j : Fin d, c j • toReal (v j)}

/-- Diagonal sum `D = ∑_{j=1}^d v_j` of a lattice box. -/
def boxDiag {d : ℕ} (v : Fin d → Fin d → ℤ) : Fin d → ℤ :=
  ∑ j : Fin d, v j

end OdaSelf
