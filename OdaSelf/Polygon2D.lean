/-
  OdaSelf/Polygon2D.lean
  Self-contained (axiom-free) proof of Oda's conjecture in dimension 2 for two smooth
  lattice polygons sharing the same smooth 2D normal fan `Γ`, via 2D `BoxCovering` (`d = 2`).
-/
import OdaSelf.Defs
import OdaSelf.LocalCriterion
import OdaSelf.BoxCovering
import OdaSelf.Chart
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section

open scoped BigOperators Matrix Pointwise

namespace OdaSelf

/-- Unimodular integer inverse of a `2×2` matrix `A` with `|det A| = 1`. -/
def unimodInv2 (A : Matrix (Fin 2) (Fin 2) ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  A.det • A.adjugate

lemma mul_unimodInv2 {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : |A.det| = 1) :
    A * unimodInv2 A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  calc A * unimodInv2 A = A.det • (A * A.adjugate) := by rw [unimodInv2, mul_smul_comm]
    _ = A.det • (A.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [Matrix.mul_adjugate]
    _ = (A.det * A.det) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by rw [smul_smul]
    _ = 1 := by rw [hsq, one_smul]

lemma unimodInv2_mul {A : Matrix (Fin 2) (Fin 2) ℤ} (hdet : |A.det| = 1) :
    unimodInv2 A * A = 1 := by
  have hsq : A.det * A.det = 1 := by
    rcases abs_eq (by norm_num : (0 : ℤ) ≤ 1) |>.mp hdet with h | h <;> simp [h]
  calc unimodInv2 A * A = A.det • (A.adjugate * A) := by rw [unimodInv2, smul_mul_assoc]
    _ = A.det • (A.det • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by rw [Matrix.adjugate_mul]
    _ = (A.det * A.det) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by rw [smul_smul]
    _ = 1 := by rw [hsq, one_smul]

/-- A complete smooth 2D fan in `ℝ^2` with codimension-1 wall adjacency `adj`. -/
structure SmoothFan2D where
  RayIdx : Type
  ConeIdx : Type
  [rayFintype : Fintype RayIdx]
  [coneFintype : Fintype ConeIdx]
  [rayDecEq : DecidableEq RayIdx]
  [coneDecEq : DecidableEq ConeIdx]
  [coneNonempty : Nonempty ConeIdx]
  ray : RayIdx → (Fin 2 → ℤ)
  coneRays : ConeIdx → Fin 2 → RayIdx
  cone_unimod : ∀ σ, |(Matrix.of (fun j k => ray (coneRays σ j) k)).det| = 1
  complete : ∀ w : Fin 2 → ℝ, ∃ σ : ConeIdx, ∃ c : Fin 2 → ℝ,
    (∀ j, 0 ≤ c j) ∧ w = ∑ j : Fin 2, c j • toReal (ray (coneRays σ j))
  ray_in_cone : ∀ i : RayIdx, ∃ σ : ConeIdx, ∃ j : Fin 2, coneRays σ j = i
  adj : ConeIdx → Fin 2 → ConeIdx
  adj_shares : ∀ σ j (l : Fin 2), l ≠ j → ∃ m : Fin 2, coneRays (adj σ j) m = coneRays σ l
  adj_not_mem : ∀ σ j (m : Fin 2), coneRays (adj σ j) m ≠ coneRays σ j
  adj_opp_pairing : ∀ σ j, ∃ opp : Fin 2,
    (∀ l, coneRays σ l ≠ coneRays (adj σ j) opp) ∧
    intPairing (ray (coneRays (adj σ j) opp))
      (fun k => -(unimodInv2 (Matrix.of (fun a b => ray (coneRays σ a) b)) k j)) = 1

attribute [instance] SmoothFan2D.rayFintype SmoothFan2D.coneFintype
  SmoothFan2D.rayDecEq SmoothFan2D.coneDecEq SmoothFan2D.coneNonempty

namespace SmoothFan2D

def coneMatrix (Γ : SmoothFan2D) (σ : Γ.ConeIdx) : Matrix (Fin 2) (Fin 2) ℤ :=
  Matrix.of (fun j k => Γ.ray (Γ.coneRays σ j) k)

def edgeStep (Γ : SmoothFan2D) (σ : Γ.ConeIdx) (j : Fin 2) : Fin 2 → ℤ :=
  fun k => -(unimodInv2 (Γ.coneMatrix σ) k j)

lemma intPairing_coneRay_edgeStep (Γ : SmoothFan2D) (σ : Γ.ConeIdx) (l j : Fin 2) :
    intPairing (Γ.ray (Γ.coneRays σ l)) (Γ.edgeStep σ j) = if l = j then -1 else 0 := by
  have hmul := mul_unimodInv2 (Γ.cone_unimod σ)
  have hentry := congrFun (congrFun hmul l) j
  simp only [Matrix.mul_apply, Matrix.one_apply, Matrix.of_apply] at hentry
  dsimp [intPairing, edgeStep]
  have hneg : ∑ k : Fin 2, Γ.ray (Γ.coneRays σ l) k * -(unimodInv2 (Γ.coneMatrix σ) k j)
      = -(∑ k : Fin 2, Γ.ray (Γ.coneRays σ l) k * unimodInv2 (Γ.coneMatrix σ) k j) := by
    simp [mul_neg, Finset.sum_neg_distrib]
  rw [hneg]
  change -(∑ k : Fin 2, (Γ.coneMatrix σ) l k * unimodInv2 (Γ.coneMatrix σ) k j) = _
  have hentry' : ∑ k : Fin 2, Γ.coneMatrix σ l k * unimodInv2 (Γ.coneMatrix σ) k j
      = if l = j then 1 else 0 := by
    simpa [coneMatrix] using hentry
  rw [hentry']
  split_ifs <;> norm_num

lemma expand_in_edgeBasis (Γ : SmoothFan2D) (σ : Γ.ConeIdx) (x : Fin 2 → ℤ) :
    x = ∑ j : Fin 2, (-intPairing (Γ.ray (Γ.coneRays σ j)) x) • Γ.edgeStep σ j := by
  have hmul := unimodInv2_mul (Γ.cone_unimod σ)
  ext k
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, edgeStep, intPairing]
  have h1 : ∑ j : Fin 2, -(∑ m : Fin 2, Γ.ray (Γ.coneRays σ j) m * x m) *
      -(unimodInv2 (Γ.coneMatrix σ) k j)
      = ∑ m : Fin 2, (∑ j : Fin 2, unimodInv2 (Γ.coneMatrix σ) k j * Γ.coneMatrix σ j m) * x m := by
    simp only [neg_mul, mul_neg, neg_neg, Finset.sum_mul, coneMatrix, Matrix.of_apply]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun m _ => Finset.sum_congr rfl fun j _ => by ring
  rw [h1]
  have h2 : ∀ m : Fin 2,
      ∑ j : Fin 2, unimodInv2 (Γ.coneMatrix σ) k j * Γ.coneMatrix σ j m
        = if k = m then 1 else 0 := by
    intro m
    have hm := congrFun (congrFun hmul k) m
    simpa [coneMatrix, Matrix.mul_apply, Matrix.one_apply] using hm
  simp [h2]

lemma edgeBasis_unimod (Γ : SmoothFan2D) (σ : Γ.ConeIdx) :
    |(Matrix.of (fun j k => Γ.edgeStep σ j k)).det| = 1 := by
  have hmat : Matrix.of (fun j k => Γ.edgeStep σ j k) = -(unimodInv2 (Γ.coneMatrix σ))ᵀ := by
    ext j k; simp [edgeStep]
  rw [hmat, Matrix.det_neg, Matrix.det_transpose]
  have hdet1 : |(Γ.coneMatrix σ).det| = 1 := Γ.cone_unimod σ
  have hmul : Γ.coneMatrix σ * unimodInv2 (Γ.coneMatrix σ) = 1 := mul_unimodInv2 hdet1
  have hdet_mul : (Γ.coneMatrix σ).det * (unimodInv2 (Γ.coneMatrix σ)).det = 1 := by
    rw [← Matrix.det_mul, hmul, Matrix.det_one]
  have habs_mul : |(Γ.coneMatrix σ).det| * |(unimodInv2 (Γ.coneMatrix σ)).det| = 1 := by
    rw [← abs_mul, hdet_mul]; norm_num
  rw [hdet1, one_mul] at habs_mul
  simp [habs_mul]

lemma coneRays_injective (Γ : SmoothFan2D) (σ : Γ.ConeIdx) :
    Function.Injective (Γ.coneRays σ) := by
  intro j1 j2 h
  by_contra hne
  have hdet0 : (Γ.coneMatrix σ).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by ext k; simp [SmoothFan2D.coneMatrix, h])
  have hunim : |(Γ.coneMatrix σ).det| = 1 := Γ.cone_unimod σ
  rw [hdet0] at hunim
  norm_num at hunim

end SmoothFan2D

/-- A full-dimensional smooth 2D lattice polygon with normal fan `Γ`. -/
structure SmoothPolygon2D (Γ : SmoothFan2D) where
  h : Γ.RayIdx → ℤ
  vertex : Γ.ConeIdx → (Fin 2 → ℤ)
  vertex_le : ∀ σ i, intPairing (Γ.ray i) (vertex σ) ≤ h i
  vertex_tight : ∀ σ (j : Fin 2),
    intPairing (Γ.ray (Γ.coneRays σ j)) (vertex σ) = h (Γ.coneRays σ j)
  vertex_strict : ∀ σ i, (∀ j : Fin 2, Γ.coneRays σ j ≠ i) →
    intPairing (Γ.ray i) (vertex σ) < h i

namespace SmoothPolygon2D

variable {Γ : SmoothFan2D}

def toSet (A : SmoothPolygon2D Γ) : Set (Fin 2 → ℝ) :=
  {x | ∀ i : Γ.RayIdx, pairing (toReal (Γ.ray i)) x ≤ (A.h i : ℝ)}

lemma vertex_mem (A : SmoothPolygon2D Γ) (σ : Γ.ConeIdx) :
    toReal (A.vertex σ) ∈ A.toSet := by
  intro i; rw [pairing_toReal]; exact_mod_cast A.vertex_le σ i

lemma convex_toSet (A : SmoothPolygon2D Γ) : Convex ℝ A.toSet := by
  intro x hx y hy a b ha hb hab i
  rw [pairing_add_right, pairing_smul_right, pairing_smul_right]
  calc a * pairing (toReal (Γ.ray i)) x + b * pairing (toReal (Γ.ray i)) y
      ≤ a * (A.h i : ℝ) + b * (A.h i : ℝ) :=
        add_le_add (mul_le_mul_of_nonneg_left (hx i) ha) (mul_le_mul_of_nonneg_left (hy i) hb)
    _ = (a + b) * (A.h i : ℝ) := (add_mul a b _).symm
    _ = (A.h i : ℝ) := by rw [hab, one_mul]

def edgeLength (A : SmoothPolygon2D Γ) (σ : Γ.ConeIdx) (j : Fin 2) : ℤ :=
  A.h (Γ.coneRays σ j) - intPairing (Γ.ray (Γ.coneRays σ j)) (A.vertex (Γ.adj σ j))

lemma edgeLength_pos (A : SmoothPolygon2D Γ) (σ : Γ.ConeIdx) (j : Fin 2) :
    1 ≤ A.edgeLength σ j := by
  have hlt := A.vertex_strict (Γ.adj σ j) (Γ.coneRays σ j) (Γ.adj_not_mem σ j)
  dsimp [edgeLength]; omega

lemma vertex_adj_eq (A : SmoothPolygon2D Γ) (σ : Γ.ConeIdx) (j : Fin 2) :
    A.vertex (Γ.adj σ j) = A.vertex σ + A.edgeLength σ j • Γ.edgeStep σ j := by
  have hdiff := Γ.expand_in_edgeBasis σ (A.vertex (Γ.adj σ j) - A.vertex σ)
  have hcoeff : ∀ l : Fin 2,
      -intPairing (Γ.ray (Γ.coneRays σ l)) (A.vertex (Γ.adj σ j) - A.vertex σ)
        = if l = j then A.edgeLength σ j else 0 := by
    intro l
    rw [intPairing_sub_right, A.vertex_tight σ l]
    by_cases hlj : l = j
    · subst hlj; simp [edgeLength]
    · simp only [ite_eq_right hlj]
      obtain ⟨m, hm⟩ := Γ.adj_shares σ j l hlj
      rw [← hm, A.vertex_tight (Γ.adj σ j) m, hm]; ring
  have hsum : A.vertex (Γ.adj σ j) - A.vertex σ = A.edgeLength σ j • Γ.edgeStep σ j := by
    rw [hdiff]; simp [hcoeff]
  exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using hsum)

lemma first_step_mem (A : SmoothPolygon2D Γ) (σ : Γ.ConeIdx) (j : Fin 2) :
    toReal (A.vertex σ + Γ.edgeStep σ j) ∈ A.toSet := by
  have hlen := A.edgeLength_pos σ j
  have hlen_r : (1 : ℝ) ≤ (A.edgeLength σ j : ℝ) := by exact_mod_cast hlen
  have hpos : (0 : ℝ) < (A.edgeLength σ j : ℝ) := by linarith
  have hcomb : toReal (A.vertex σ + Γ.edgeStep σ j)
      = (1 - (A.edgeLength σ j : ℝ)⁻¹) • toReal (A.vertex σ)
        + (A.edgeLength σ j : ℝ)⁻¹ • toReal (A.vertex (Γ.adj σ j)) := by
    rw [A.vertex_adj_eq σ j, toReal_add, toReal_add, toReal_smul]
    ext k; simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have hne : (A.edgeLength σ j : ℝ) ≠ 0 := ne_of_gt hpos
    field_simp [hne]; ring
  rw [hcomb]
  exact A.convex_toSet (A.vertex_mem σ) (A.vertex_mem (Γ.adj σ j))
    (by have := inv_le_one_of_one_le₀ hlen_r; linarith)
    (inv_nonneg.mpr (le_of_lt hpos)) (by ring)

def add (A B : SmoothPolygon2D Γ) : SmoothPolygon2D Γ where
  h i := A.h i + B.h i
  vertex σ := A.vertex σ + B.vertex σ
  vertex_le σ i := by rw [intPairing_add_right]; exact add_le_add (A.vertex_le σ i) (B.vertex_le σ i)
  vertex_tight σ j := by rw [intPairing_add_right, A.vertex_tight σ j, B.vertex_tight σ j]
  vertex_strict σ i hi := by rw [intPairing_add_right]; exact add_lt_add (A.vertex_strict σ i hi) (B.vertex_strict σ i hi)

lemma subset_convexHull_vertices (A : SmoothPolygon2D Γ)
    {y : Fin 2 → ℝ} (hy : y ∈ A.toSet) :
    y ∈ convexHull ℝ (Set.range (fun σ : Γ.ConeIdx => toReal (A.vertex σ))) := by
  by_contra hnot
  have hcomp : IsCompact (convexHull ℝ (Set.range (fun σ : Γ.ConeIdx => toReal (A.vertex σ)))) :=
    (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)
  obtain ⟨f, u, hfu, hfy⟩ :=
    geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcomp.isClosed hnot
  let w : Fin 2 → ℝ := fun k => f (Pi.single k 1)
  have hf_eq : ∀ x : Fin 2 → ℝ, f x = pairing w x := by
    intro x
    have hx : x = ∑ k : Fin 2, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]; simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨σ, c, hc_nonneg, hw⟩ := Γ.complete w
  have hpair_le : pairing w y ≤ pairing w (toReal (A.vertex σ)) := by
    rw [hw, pairing_sum_left, pairing_sum_left]
    refine Finset.sum_le_sum fun j _ => ?_
    rw [pairing_smul_left, pairing_smul_left, pairing_toReal, A.vertex_tight σ j]
    exact mul_le_mul_of_nonneg_left (hy (Γ.coneRays σ j)) (hc_nonneg j)
  have hvert : f (toReal (A.vertex σ)) < u :=
    hfu (toReal (A.vertex σ)) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
  rw [hf_eq] at hvert hfy
  linarith

end SmoothPolygon2D

/-! ### Self-contained 2D Oda proof via `BoxCovering` (`d = 2`) -/

def D2 {Γ : SmoothFan2D} (A : SmoothPolygon2D Γ) (i : Γ.RayIdx) (p : Fin 2 → ℤ) : ℤ :=
  A.h i - intPairing (Γ.ray i) p

def E2 (Γ : SmoothFan2D) (i : Γ.RayIdx) (v : Fin 2 → ℤ) : ℤ :=
  intPairing (Γ.ray i) v

def InP2 {Γ : SmoothFan2D} (A : SmoothPolygon2D Γ) (p : Fin 2 → ℤ) : Prop :=
  ∀ i, 0 ≤ D2 A i p

def Split2D {Γ : SmoothFan2D} (A B : SmoothPolygon2D Γ) (z : Fin 2 → ℤ) : Prop :=
  ∃ a b : Fin 2 → ℤ, InP2 A a ∧ InP2 B b ∧ a + b = z

lemma in_iff2 {Γ : SmoothFan2D} {A : SmoothPolygon2D Γ} {p : Fin 2 → ℤ} :
    InP2 A p ↔ toReal p ∈ A.toSet := by
  constructor
  · intro h i; rw [pairing_toReal]; exact_mod_cast sub_nonneg.mp (h i)
  · intro h i; have hi := h i; rw [pairing_toReal] at hi
    exact sub_nonneg.mpr (by exact_mod_cast hi)

@[simp] lemma D2_add {Γ : SmoothFan2D} (A : SmoothPolygon2D Γ) (i : Γ.RayIdx) (p v : Fin 2 → ℤ) :
    D2 A i (p + v) = D2 A i p - E2 Γ i v := by
  unfold D2 E2; rw [intPairing_add_right]; ring

@[simp] lemma E2_mul {Γ : SmoothFan2D} (i : Γ.RayIdx) (v : Fin 2 → ℤ) (n : ℤ) :
    E2 Γ i (n • v) = n * E2 Γ i v :=
  intPairing_smul_right _ _ _

@[simp] lemma D2_tight {Γ : SmoothFan2D} (A : SmoothPolygon2D Γ) (σ : Γ.ConeIdx) (j : Fin 2) :
    D2 A (Γ.coneRays σ j) (A.vertex σ) = 0 :=
  sub_eq_zero.mpr (A.vertex_tight σ j).symm

private lemma fin2_exhaust {a b : Fin 2} (hab : a ≠ b) (x : Fin 2) : x = a ∨ x = b := by
  revert a b hab x; decide

private lemma interval2 {Γ : SmoothFan2D} {A : SmoothPolygon2D Γ} {p v : Fin 2 → ℤ} {a x : ℤ}
    (h0 : InP2 A p) (ha : InP2 A (p + a • v)) (hx : 0 ≤ x) (hxa : x ≤ a) :
    InP2 A (p + x • v) := by
  intro i
  have h := ha i
  simp only [D2_add, E2_mul] at h ⊢
  rcases le_total 0 (E2 Γ i v) with he | he
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hxa he).trans (sub_nonneg.mp h))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hx he).trans (h0 i))

private lemma adj_cone_data2 (Γ : SmoothFan2D) (σ : Γ.ConeIdx) {j l : Fin 2} (hjl : j ≠ l) :
    let τ := Γ.adj σ j
    ∃ opp m : Fin 2,
      opp ≠ m ∧
      Γ.coneRays τ m = Γ.coneRays σ l ∧
      (∀ k, Γ.coneRays σ k ≠ Γ.coneRays τ opp) ∧
      intPairing (Γ.ray (Γ.coneRays τ opp)) (Γ.edgeStep σ j) = 1 ∧
      Γ.edgeStep τ m = Γ.edgeStep σ l -
        intPairing (Γ.ray (Γ.coneRays τ opp)) (Γ.edgeStep σ l) • Γ.edgeStep σ j := by
  intro τ
  obtain ⟨opp, hopp_ne, hopp_pair⟩ := Γ.adj_opp_pairing σ j
  obtain ⟨m, hm⟩ := Γ.adj_shares σ j l hjl.symm
  have hom : opp ≠ m := fun heq => hopp_ne l (heq ▸ hm).symm
  have hp_ej : intPairing (Γ.ray (Γ.coneRays τ opp)) (Γ.edgeStep σ j) = 1 := hopp_pair
  refine ⟨opp, m, hom, hm, hopp_ne, hp_ej, ?_⟩
  let v := Γ.edgeStep σ l - intPairing (Γ.ray (Γ.coneRays τ opp)) (Γ.edgeStep σ l) • Γ.edgeStep σ j
  have hexp := Γ.expand_in_edgeBasis τ v
  have hcoeff : ∀ idx : Fin 2,
      -intPairing (Γ.ray (Γ.coneRays τ idx)) v = if idx = m then 1 else 0 := by
    intro idx
    rcases fin2_exhaust hom idx with rfl | rfl
    · dsimp only [v]; rw [intPairing_sub_right, intPairing_smul_right, hp_ej]; simp [hom]
    · dsimp only [τ, v]
      rw [hm, intPairing_sub_right, intPairing_smul_right,
          Γ.intPairing_coneRay_edgeStep σ l l, Γ.intPairing_coneRay_edgeStep σ l j]
      simp [hjl.symm]
  change Γ.edgeStep τ m = v
  symm
  calc v = ∑ idx : Fin 2, (-intPairing (Γ.ray (Γ.coneRays τ idx)) v) • Γ.edgeStep τ idx := hexp
    _ = ∑ idx : Fin 2, (if idx = m then (1 : ℤ) else 0) • Γ.edgeStep τ idx :=
          Finset.sum_congr rfl fun idx _ => by rw [hcoeff idx]
    _ = Γ.edgeStep τ m := by simp

private lemma translate_latticeBox2_subset_of_corners {S : Set (Fin 2 → ℝ)} (hS : Convex ℝ S)
    (p : Fin 2 → ℝ) (v : Fin 2 → Fin 2 → ℤ)
    (h00 : p ∈ S) (h10 : p + toReal (v 0) ∈ S)
    (h01 : p + toReal (v 1) ∈ S) (h11 : p + toReal (v 0) + toReal (v 1) ∈ S) :
    ∀ b ∈ latticeBox v, p + b ∈ S := by
  rintro b ⟨c, hc, rfl⟩
  have hc0l : 0 ≤ 1 - c 0 := by linarith [(hc 0).2]
  have hc1l : 0 ≤ 1 - c 1 := by linarith [(hc 1).2]
  have s0 : p + c 0 • toReal (v 0) ∈ S := by
    have h := hS h00 h10 hc0l (hc 0).1 (by ring)
    convert h using 1; ext k; simp; ring
  have s1 : p + c 0 • toReal (v 0) + toReal (v 1) ∈ S := by
    have h := hS h01 h11 hc0l (hc 0).1 (by ring)
    convert h using 1; ext k; simp; ring
  have u : p + c 0 • toReal (v 0) + c 1 • toReal (v 1) ∈ S := by
    have h := hS s0 s1 hc1l (hc 1).1 (by ring)
    convert h using 1; ext k; simp; ring
  convert u using 1; ext k; simp [Fin.sum_univ_two]; ring

private lemma local_criterion_2d {Γ : SmoothFan2D}
    (A B : SmoothPolygon2D Γ) (z : Fin 2 → ℝ)
    (v : Γ.ConeIdx → Fin 2 → Fin 2 → ℤ)
    (hAbox : ∀ σ, ∀ b ∈ latticeBox (v σ), toReal (A.vertex σ) + b ∈ A.toSet)
    (hBbox : ∀ σ, ∀ b ∈ latticeBox (v σ), toReal (B.vertex σ) + b ∈ B.toSet)
    (hdepth : ∀ σ (j : Fin 2),
      -pairing (toReal (Γ.ray (Γ.coneRays σ j))) (toReal (boxDiag (v σ)))
        ≤ (A.h (Γ.coneRays σ j) : ℝ) + (B.h (Γ.coneRays σ j) : ℝ) -
          pairing (toReal (Γ.ray (Γ.coneRays σ j))) z) :
    ∃ lam : Γ.ConeIdx → ℝ,
      (∀ σ, 0 ≤ lam σ) ∧ (∑ σ : Γ.ConeIdx, lam σ = 1) ∧
      ∀ b : Γ.ConeIdx → (Fin 2 → ℝ), (∀ σ, b σ ∈ latticeBox (v σ)) →
        (∑ σ : Γ.ConeIdx, lam σ • (toReal (A.vertex σ) + b σ)) ∈ A.toSet ∧
        z - (∑ σ : Γ.ConeIdx, lam σ • (toReal (A.vertex σ) + b σ)) ∈ B.toSet := by
  let c : Γ.ConeIdx → (Fin 2 → ℝ) := fun σ =>
    toReal (A.vertex σ) + toReal (B.vertex σ) + toReal (boxDiag (v σ))
  have hz_hull : z ∈ convexHull ℝ (Set.range c) := by
    by_contra hnot
    have hcomp : IsCompact (convexHull ℝ (Set.range c)) :=
      (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f, u, hfu, hfz⟩ :=
      geometric_hahn_banach_closed_point (convex_convexHull ℝ _) hcomp.isClosed hnot
    let w : Fin 2 → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin 2 → ℝ, f x = pairing w x := by
      intro x
      have hx : x = ∑ k : Fin 2, x k • Pi.single k (1 : ℝ) := by ext j; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]; simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
    obtain ⟨σ, a, ha, hw⟩ := Γ.complete w
    have hle : pairing w z ≤ pairing w (c σ) := by
      rw [hw, pairing_sum_left, pairing_sum_left]
      refine Finset.sum_le_sum fun j _ => ?_
      rw [pairing_smul_left, pairing_smul_left]
      refine mul_le_mul_of_nonneg_left ?_ (ha j)
      have hd := hdepth σ j
      simp only [c, pairing_add_right, pairing_toReal, A.vertex_tight σ j, B.vertex_tight σ j] at hd ⊢
      linarith
    have hcu : f (c σ) < u := hfu (c σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
    rw [hf_eq] at hcu hfz; linarith
  obtain ⟨lam, hlam0, hlam1, hz_eq⟩ := mem_convexHull_range_iff_exists_weights c hz_hull
  refine ⟨lam, hlam0, hlam1, fun b hb => ⟨?_, ?_⟩⟩
  · exact A.convex_toSet.sum_mem (fun σ _ => hlam0 σ) hlam1 (fun σ _ => hAbox σ (b σ) (hb σ))
  · have hsub : z - ∑ σ : Γ.ConeIdx, lam σ • (toReal (A.vertex σ) + b σ)
        = ∑ σ : Γ.ConeIdx, lam σ • (toReal (B.vertex σ) + (toReal (boxDiag (v σ)) - b σ)) := by
      rw [← hz_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← smul_sub]; congr 1; simp only [c]; abel
    rw [hsub]
    exact B.convex_toSet.sum_mem (fun σ _ => hlam0 σ) hlam1
      (fun σ _ => hBbox σ _ (latticeBox_compl (v σ) (hb σ)))

private lemma split2d_depth_zero {Γ : SmoothFan2D} (A B : SmoothPolygon2D Γ) (z : Fin 2 → ℤ)
    (hz : InP2 (A.add B) z) (r : Γ.RayIdx) (hr : D2 (A.add B) r z = 0) :
    Split2D A B z := by
  obtain ⟨σ, j, rfl⟩ := Γ.ray_in_cone r
  let k : Fin 2 := if j = 0 then 1 else 0
  have hjk : j ≠ k := by fin_cases j <;> decide
  obtain ⟨opp, _, _, _, _, hw_pair, _⟩ := adj_cone_data2 Γ σ hjk.symm
  let w := Γ.coneRays (Γ.adj σ k) opp
  have hw_size (M : SmoothPolygon2D Γ) : D2 M w (M.vertex σ) = M.edgeLength σ k := by
    have ht := D2_tight M (Γ.adj σ k) opp
    rw [M.vertex_adj_eq σ k, D2_add, E2_mul] at ht
    change D2 M w (M.vertex σ) - M.edgeLength σ k * intPairing (Γ.ray w) (Γ.edgeStep σ k) = 0 at ht
    rw [hw_pair, mul_one] at ht; exact sub_eq_zero.mp ht
  let Y : ℤ := D2 (A.add B) (Γ.coneRays σ k) z
  have hz_eq : z = (A.add B).vertex σ + Y • Γ.edgeStep σ k := by
    have h := Γ.expand_in_edgeBasis σ (z - (A.add B).vertex σ)
    have hu : (Finset.univ : Finset (Fin 2)) = {j, k} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin2_exhaust hjk x
    rw [hu, Finset.sum_insert (by simp [hjk]), Finset.sum_singleton] at h
    have hj0 : -intPairing (Γ.ray (Γ.coneRays σ j)) (z - (A.add B).vertex σ) = 0 := by
      rw [intPairing_sub_right, (A.add B).vertex_tight σ j, neg_sub]; exact hr
    have hkY : -intPairing (Γ.ray (Γ.coneRays σ k)) (z - (A.add B).vertex σ) = Y := by
      rw [intPairing_sub_right, (A.add B).vertex_tight σ k, neg_sub]; rfl
    rw [hj0, zero_smul, zero_add, hkY] at h
    exact eq_add_of_sub_eq' (by simpa [sub_eq_add_neg, add_comm] using h)
  have hY0 : 0 ≤ Y := hz (Γ.coneRays σ k)
  have hYle : Y ≤ A.edgeLength σ k + B.edgeLength σ k := by
    have hwz := hz w
    rw [hz_eq, D2_add, E2_mul, hw_size] at hwz
    have hadd : (A.add B).edgeLength σ k = A.edgeLength σ k + B.edgeLength σ k := by
      simp only [SmoothPolygon2D.edgeLength, SmoothPolygon2D.add, intPairing_add_right]; ring
    change 0 ≤ (A.add B).edgeLength σ k - Y * intPairing (Γ.ray w) (Γ.edgeStep σ k) at hwz
    rw [hw_pair, mul_one, hadd] at hwz; omega
  let y : ℤ := min Y (A.edgeLength σ k)
  have hA_end : InP2 A (A.vertex σ + A.edgeLength σ k • Γ.edgeStep σ k) := by
    rw [← A.vertex_adj_eq σ k]; exact in_iff2.mpr (A.vertex_mem _)
  have hB_end : InP2 B (B.vertex σ + B.edgeLength σ k • Γ.edgeStep σ k) := by
    rw [← B.vertex_adj_eq σ k]; exact in_iff2.mpr (B.vertex_mem _)
  have hBpos := B.edgeLength_pos σ k
  refine ⟨A.vertex σ + y • Γ.edgeStep σ k, B.vertex σ + (Y - y) • Γ.edgeStep σ k,
    interval2 (in_iff2.mpr (A.vertex_mem σ)) hA_end (le_min hY0 (by linarith [A.edgeLength_pos σ k])) (min_le_right _ _),
    interval2 (in_iff2.mpr (B.vertex_mem σ)) hB_end (by dsimp [y]; omega) (by dsimp [y]; omega), ?_⟩
  rw [hz_eq]; simp only [SmoothPolygon2D.add, sub_smul]; abel

private lemma split2d_of_unit_triangle {Γ : SmoothFan2D} (A B L : SmoothPolygon2D Γ) (z : Fin 2 → ℤ)
    (hz : InP2 (A.add B) z) (σ : Γ.ConeIdx)
    (hnot : ¬ InP2 L (L.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1)) :
    Split2D A B z := by
  have hnot' : toReal (L.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1) ∉ L.toSet :=
    fun h => hnot (in_iff2.mpr h)
  obtain ⟨opp0, m0, _, hm0, _, hp_e0, hstep0⟩ := adj_cone_data2 Γ σ (by decide : (0 : Fin 2) ≠ 1)
  obtain ⟨opp1, m1, _, hm1, _, hp_e1, hstep1⟩ := adj_cone_data2 Γ σ (by decide : (1 : Fin 2) ≠ 0)
  let τ0 := Γ.adj σ 0; let τ1 := Γ.adj σ 1
  let w0 := Γ.coneRays τ0 opp0; let w1 := Γ.coneRays τ1 opp1
  let γ0 := intPairing (Γ.ray w0) (Γ.edgeStep σ 1)
  let γ1 := intPairing (Γ.ray w1) (Γ.edgeStep σ 0)
  let ℓ0 := L.edgeLength σ 0; let ℓ1 := L.edgeLength σ 1
  have hℓ0_pos : 1 ≤ ℓ0 := L.edgeLength_pos σ 0
  have hℓ1_pos : 1 ≤ ℓ1 := L.edgeLength_pos σ 1
  have hq0 : toReal (L.vertex σ + (ℓ0 - γ0) • Γ.edgeStep σ 0 + Γ.edgeStep σ 1) ∈ L.toSet := by
    have h := L.first_step_mem τ0 m0
    have heq : L.vertex τ0 + Γ.edgeStep τ0 m0 = L.vertex σ + (ℓ0 - γ0) • Γ.edgeStep σ 0 + Γ.edgeStep σ 1 := by
      rw [L.vertex_adj_eq σ 0, hstep0]; ext idx; simp [ℓ0, γ0, w0]; ring
    rwa [heq] at h
  have hg0_le : γ0 ≤ ℓ0 := by
    have h := in_iff2.mpr hq0 (Γ.coneRays σ 0)
    simp only [D2_add, E2_mul, D2_tight] at h
    have h00 : E2 Γ (Γ.coneRays σ 0) (Γ.edgeStep σ 0) = -1 := by simp [E2, Γ.intPairing_coneRay_edgeStep]
    have h01 : E2 Γ (Γ.coneRays σ 0) (Γ.edgeStep σ 1) = 0 := by simp [E2, Γ.intPairing_coneRay_edgeStep]
    rw [h00, h01] at h; omega
  have hg0_eq : γ0 = ℓ0 := by
    by_contra hne
    have hr : 1 ≤ ℓ0 - γ0 := by omega
    have hr_r : (1 : ℝ) ≤ ((ℓ0 - γ0 : ℤ) : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < ((ℓ0 - γ0 : ℤ) : ℝ) := by linarith
    have hcomb : toReal (L.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1)
        = (1 - ((ℓ0 - γ0 : ℤ) : ℝ)⁻¹) • toReal (L.vertex σ + Γ.edgeStep σ 1)
          + ((ℓ0 - γ0 : ℤ) : ℝ)⁻¹ • toReal (L.vertex σ + (ℓ0 - γ0) • Γ.edgeStep σ 0 + Γ.edgeStep σ 1) := by
      ext idx
      simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
      have hne0 : (ℓ0 : ℝ) - (γ0 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
      field_simp [hne0]; ring
    exact hnot' (hcomb ▸ L.convex_toSet (L.first_step_mem σ 1) hq0
      (by have := inv_le_one_of_one_le₀ hr_r; linarith) (inv_nonneg.mpr (le_of_lt hr_pos)) (by ring))
  have hw0_at : L.h w0 - intPairing (Γ.ray w0) (L.vertex σ) = ℓ0 := by
    have ht := L.vertex_tight τ0 opp0
    rw [L.vertex_adj_eq σ 0, intPairing_add_right, intPairing_smul_right] at ht
    change intPairing (Γ.ray w0) (L.vertex σ) + ℓ0 * intPairing (Γ.ray w0) (Γ.edgeStep σ 0) = L.h w0 at ht
    rw [hp_e0] at ht; linarith
  have hℓ1_eq : ℓ1 = 1 := by
    have hle := L.vertex_le τ1 w0
    rw [L.vertex_adj_eq σ 1, intPairing_add_right, intPairing_smul_right] at hle
    change intPairing (Γ.ray w0) (L.vertex σ) + ℓ1 * γ0 ≤ L.h w0 at hle
    have : ℓ1 * ℓ0 ≤ ℓ0 := by rw [← hg0_eq]; linarith
    nlinarith
  have hq1 : toReal (L.vertex σ + (ℓ1 - γ1) • Γ.edgeStep σ 1 + Γ.edgeStep σ 0) ∈ L.toSet := by
    have h := L.first_step_mem τ1 m1
    have heq : L.vertex τ1 + Γ.edgeStep τ1 m1 = L.vertex σ + (ℓ1 - γ1) • Γ.edgeStep σ 1 + Γ.edgeStep σ 0 := by
      rw [L.vertex_adj_eq σ 1, hstep1]; ext idx; simp [ℓ1, γ1, w1]; ring
    rwa [heq] at h
  have hg1_le : γ1 ≤ ℓ1 := by
    have h := in_iff2.mpr hq1 (Γ.coneRays σ 1)
    simp only [D2_add, E2_mul, D2_tight] at h
    have h11 : E2 Γ (Γ.coneRays σ 1) (Γ.edgeStep σ 1) = -1 := by simp [E2, Γ.intPairing_coneRay_edgeStep]
    have h10 : E2 Γ (Γ.coneRays σ 1) (Γ.edgeStep σ 0) = 0 := by simp [E2, Γ.intPairing_coneRay_edgeStep]
    rw [h11, h10] at h; omega
  have hg1_eq : γ1 = ℓ1 := by
    by_contra hne
    have hr : 1 ≤ ℓ1 - γ1 := by omega
    have hr_r : (1 : ℝ) ≤ ((ℓ1 - γ1 : ℤ) : ℝ) := by exact_mod_cast hr
    have hr_pos : (0 : ℝ) < ((ℓ1 - γ1 : ℤ) : ℝ) := by linarith
    have hcomb : toReal (L.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1)
        = (1 - ((ℓ1 - γ1 : ℤ) : ℝ)⁻¹) • toReal (L.vertex σ + Γ.edgeStep σ 0)
          + ((ℓ1 - γ1 : ℤ) : ℝ)⁻¹ • toReal (L.vertex σ + (ℓ1 - γ1) • Γ.edgeStep σ 1 + Γ.edgeStep σ 0) := by
      ext idx
      simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
      have hne0 : (ℓ1 : ℝ) - (γ1 : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
      field_simp [hne0]; ring
    exact hnot' (hcomb ▸ L.convex_toSet (L.first_step_mem σ 0) hq1
      (by have := inv_le_one_of_one_le₀ hr_r; linarith) (inv_nonneg.mpr (le_of_lt hr_pos)) (by ring))
  have hw1_at : L.h w1 - intPairing (Γ.ray w1) (L.vertex σ) = ℓ1 := by
    have ht := L.vertex_tight τ1 opp1
    rw [L.vertex_adj_eq σ 1, intPairing_add_right, intPairing_smul_right] at ht
    change intPairing (Γ.ray w1) (L.vertex σ) + ℓ1 * intPairing (Γ.ray w1) (Γ.edgeStep σ 1) = L.h w1 at ht
    rw [hp_e1] at ht; linarith
  have hℓ0_eq : ℓ0 = 1 := by
    have hle := L.vertex_le τ0 w1
    rw [L.vertex_adj_eq σ 0, intPairing_add_right, intPairing_smul_right] at hle
    change intPairing (Γ.ray w1) (L.vertex σ) + ℓ0 * γ1 ≤ L.h w1 at hle
    have : ℓ0 * ℓ1 ≤ ℓ1 := by rw [← hg1_eq]; linarith
    nlinarith
  have hw0_e1 : intPairing (Γ.ray w0) (Γ.edgeStep σ 1) = 1 := by rw [← hℓ0_eq]; exact hg0_eq
  have hw0_in_τ1 : ∃ m : Fin 2, Γ.coneRays τ1 m = w0 := by
    by_contra hno; push Not at hno
    have hlt := L.vertex_strict τ1 w0 hno
    rw [L.vertex_adj_eq σ 1, intPairing_add_right, intPairing_smul_right] at hlt
    change intPairing (Γ.ray w0) (L.vertex σ) + ℓ1 * γ0 < L.h w0 at hlt
    rw [hℓ1_eq, hg0_eq, hℓ0_eq] at hlt; linarith
  obtain ⟨m_w0, hm_w0⟩ := hw0_in_τ1
  -- For EVERY smooth polygon `M` on `Γ`, `M` contains the entire triangle of side `M.edgeLength σ 0`!
  have hM_eq (M : SmoothPolygon2D Γ) : M.edgeLength σ 1 = M.edgeLength σ 0 := by
    have h0 := D2_tight M τ0 opp0
    rw [M.vertex_adj_eq σ 0, D2_add, E2_mul] at h0
    change D2 M w0 (M.vertex σ) - M.edgeLength σ 0 * intPairing (Γ.ray w0) (Γ.edgeStep σ 0) = 0 at h0
    have h1 := D2_tight M τ1 m_w0
    rw [hm_w0, M.vertex_adj_eq σ 1, D2_add, E2_mul] at h1
    change D2 M w0 (M.vertex σ) - M.edgeLength σ 1 * intPairing (Γ.ray w0) (Γ.edgeStep σ 1) = 0 at h1
    rw [hp_e0, mul_one] at h0; rw [hw0_e1, mul_one] at h1; linarith
  have hM_tri (M : SmoothPolygon2D Γ) {y t : ℤ} (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y + t ≤ M.edgeLength σ 0) :
      InP2 M (M.vertex σ + y • Γ.edgeStep σ 0 + t • Γ.edgeStep σ 1) := by
    intro i
    have h0 := in_iff2.mpr (M.vertex_mem σ) i
    have h1 := in_iff2.mpr (M.vertex_mem τ0) i
    have h2 := in_iff2.mpr (M.vertex_mem τ1) i
    rw [M.vertex_adj_eq σ 0, D2_add, E2_mul] at h1
    rw [M.vertex_adj_eq σ 1, hM_eq M, D2_add, E2_mul] at h2
    simp only [D2_add, E2_mul]
    exact tri_bound hy ht hs h0 h1 h2
  let Y : ℤ := D2 (A.add B) (Γ.coneRays σ 0) z
  let T : ℤ := D2 (A.add B) (Γ.coneRays σ 1) z
  have hz_eq : z = (A.add B).vertex σ + Y • Γ.edgeStep σ 0 + T • Γ.edgeStep σ 1 := by
    have h := Γ.expand_in_edgeBasis σ (z - (A.add B).vertex σ)
    rw [Fin.sum_univ_two] at h
    simp only [intPairing_sub_right, (A.add B).vertex_tight, neg_sub] at h
    change z - (A.add B).vertex σ = Y • Γ.edgeStep σ 0 + T • Γ.edgeStep σ 1 at h
    rw [add_assoc, ← h]; abel
  have hYT : Y + T ≤ A.edgeLength σ 0 + B.edgeLength σ 0 := by
    have hwz := hz w0
    rw [hz_eq, D2_add, D2_add, E2_mul, E2_mul] at hwz
    have h0 := D2_tight (A.add B) τ0 opp0
    rw [(A.add B).vertex_adj_eq σ 0, D2_add, E2_mul] at h0
    change D2 (A.add B) w0 ((A.add B).vertex σ) -
      (A.add B).edgeLength σ 0 * intPairing (Γ.ray w0) (Γ.edgeStep σ 0) = 0 at h0
    rw [hp_e0, mul_one] at h0
    have hadd : (A.add B).edgeLength σ 0 = A.edgeLength σ 0 + B.edgeLength σ 0 := by
      simp only [SmoothPolygon2D.edgeLength, SmoothPolygon2D.add, intPairing_add_right]; ring
    change 0 ≤ D2 (A.add B) w0 ((A.add B).vertex σ) -
      Y * intPairing (Γ.ray w0) (Γ.edgeStep σ 0) - T * intPairing (Γ.ray w0) (Γ.edgeStep σ 1) at hwz
    rw [hp_e0, hw0_e1] at hwz; linarith
  obtain ⟨y, t, hy, ht, hyt, hv, hu, hvu⟩ := alloc (A := A.edgeLength σ 0) (B := B.edgeLength σ 0)
    (by linarith [A.edgeLength_pos σ 0]) (by linarith [B.edgeLength_pos σ 0])
    (hz (Γ.coneRays σ 0)) (hz (Γ.coneRays σ 1)) hYT
  refine ⟨A.vertex σ + y • Γ.edgeStep σ 0 + t • Γ.edgeStep σ 1,
          B.vertex σ + (Y - y) • Γ.edgeStep σ 0 + (T - t) • Γ.edgeStep σ 1,
          hM_tri A hy ht hyt, hM_tri B hv hu hvu, ?_⟩
  rw [hz_eq]; simp only [SmoothPolygon2D.add, sub_smul]; abel

/-- **Self-contained 2D Oda Theorem (zero external axioms)**:
    For any two smooth 2D lattice polygons `A, B` sharing the same smooth 2D normal fan `Γ`,
    `(A + B) ∩ ℤ^2 = (A ∩ ℤ^2) + (B ∩ ℤ^2)`. -/
theorem oda_2d_smooth {Γ : SmoothFan2D} (A B : SmoothPolygon2D Γ) (z : Fin 2 → ℤ)
    (hz : InP2 (A.add B) z) : Split2D A B z := by
  by_cases h0 : ∃ r : Γ.RayIdx, D2 (A.add B) r z = 0
  · obtain ⟨r, hr⟩ := h0
    exact split2d_depth_zero A B z hz r hr
  · push Not at h0
    have hpos : ∀ r : Γ.RayIdx, 1 ≤ D2 (A.add B) r z := fun r => by have := hz r; have := h0 r; omega
    by_cases htriA : ∃ σ : Γ.ConeIdx, ¬ InP2 A (A.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1)
    · obtain ⟨σ, hnot⟩ := htriA; exact split2d_of_unit_triangle A B A z hz σ hnot
    · by_cases htriB : ∃ σ : Γ.ConeIdx, ¬ InP2 B (B.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1)
      · obtain ⟨σ, hnot⟩ := htriB; exact split2d_of_unit_triangle A B B z hz σ hnot
      · push Not at htriA htriB
        let v : Γ.ConeIdx → Fin 2 → Fin 2 → ℤ := fun σ => Γ.edgeStep σ
        have hbox (M : SmoothPolygon2D Γ)
            (h11 : ∀ σ, InP2 M (M.vertex σ + Γ.edgeStep σ 0 + Γ.edgeStep σ 1))
            (σ : Γ.ConeIdx) : ∀ b ∈ latticeBox (v σ), toReal (M.vertex σ) + b ∈ M.toSet :=
          translate_latticeBox2_subset_of_corners M.convex_toSet (toReal (M.vertex σ)) (v σ)
            (M.vertex_mem σ)
            (by simpa [v, toReal_add] using M.first_step_mem σ 0)
            (by simpa [v, toReal_add] using M.first_step_mem σ 1)
            (by simpa [v, toReal_add, add_assoc] using in_iff2.mp (h11 σ))
        have hdepth : ∀ σ (j : Fin 2),
            -pairing (toReal (Γ.ray (Γ.coneRays σ j))) (toReal (boxDiag (v σ)))
              ≤ (A.h (Γ.coneRays σ j) : ℝ) + (B.h (Γ.coneRays σ j) : ℝ) -
                pairing (toReal (Γ.ray (Γ.coneRays σ j))) (toReal z) := by
          intro σ j
          rw [pairing_toReal, pairing_toReal]
          have hdiag : -intPairing (Γ.ray (Γ.coneRays σ j)) (boxDiag (v σ)) = 1 := by
            simp only [boxDiag, v, Fin.sum_univ_two, intPairing_add_right,
              Γ.intPairing_coneRay_edgeStep]
            fin_cases j <;> norm_num
          have h1 : (1 : ℝ) ≤ (D2 (A.add B) (Γ.coneRays σ j) z : ℝ) := by
            exact_mod_cast hpos (Γ.coneRays σ j)
          have h2 : (-(intPairing (Γ.ray (Γ.coneRays σ j)) (boxDiag (v σ)) : ℝ)) = 1 := by
            exact_mod_cast hdiag
          dsimp [D2, SmoothPolygon2D.add] at h1
          push_cast at h1; linarith
        obtain ⟨lam, hlam0, hlam1, hsub⟩ :=
          local_criterion_2d A B (toReal z) v (hbox A htriA) (hbox B htriB) hdepth
        have hbasis : ∀ σ : Γ.ConeIdx, (Matrix.of (fun k l => (v σ k l : ℝ))).det ≠ 0 := by
          intro σ hd0
          let M_int : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun k l => v σ k l)
          have hcast : (Matrix.of (fun k l => (v σ k l : ℝ))).det = (M_int.det : ℝ) := by
            have hm : Matrix.of (fun k l => (v σ k l : ℝ)) = M_int.map (Int.cast : ℤ → ℝ) := by
              ext k l; rfl
            rw [hm]; simpa using ((Int.castRingHom ℝ).map_det M_int).symm
          rw [hcast] at hd0
          have hz0 : M_int.det = 0 := by exact_mod_cast hd0
          have hun : |M_int.det| = 1 := Γ.edgeBasis_unimod σ
          rw [hz0] at hun; norm_num at hun
        let shift : Fin 2 → ℝ := ∑ σ : Γ.ConeIdx, lam σ • toReal (A.vertex σ)
        obtain ⟨m, b, hb, hcov⟩ := box_average_covers v hbasis lam hlam0 hlam1 (0 - shift)
        have hmem := hsub b hb
        have hpt : (∑ σ : Γ.ConeIdx, lam σ • (toReal (A.vertex σ) + b σ)) = toReal (-m) := by
          have hsplit : (∑ σ : Γ.ConeIdx, lam σ • (toReal (A.vertex σ) + b σ))
              = shift + ∑ σ : Γ.ConeIdx, lam σ • b σ := by
            dsimp [shift]; rw [← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun σ _ => smul_add _ _ _
          rw [hsplit]; ext k
          have hk := congrFun hcov k
          simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, toReal_neg, Pi.neg_apply] at hk ⊢
          linarith
        rw [hpt] at hmem
        refine ⟨-m, z - (-m), in_iff2.mpr hmem.1, ?_, by abel⟩
        rw [in_iff2, toReal_sub]; exact hmem.2

end OdaSelf
