import CommonFan.Defs
import Mathlib.Data.Matrix.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

noncomputable section

open scoped BigOperators Matrix

namespace CommonFan

/-! ### Helper lemmas for smooth cones, boxes, and 3-element permutations -/

lemma intPairing_neg_right {d : ℕ} (u x : Fin d → ℤ) :
    intPairing u (-x) = -intPairing u x := by
  simp [intPairing, Finset.sum_neg_distrib]

lemma pairing_neg_left {d : ℕ} (u x : Fin d → ℝ) :
    pairing (-u) x = -pairing u x := by
  simp [pairing, Finset.sum_neg_distrib]

/-- The three rays of a maximal cone in a smooth fan are pairwise distinct. -/
lemma SmoothFan.coneRays_injective (F : SmoothFan) (σ : F.ConeIdx) :
    Function.Injective (F.coneRays σ) := by
  intro j1 j2 h
  by_contra hne
  have hdet0 : (F.coneMatrix σ).det = 0 :=
    Matrix.det_zero_of_row_eq hne (by ext k; simp [SmoothFan.coneMatrix, h])
  have hunim : |(F.coneMatrix σ).det| = 1 := F.cone_unimod σ
  rw [hdet0] at hunim
  norm_num at hunim

/-- The three indices of `Fin 3` are covered by any three pairwise distinct indices. -/
lemma fin3_exhaust {a b c : Fin 3} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) (x : Fin 3) :
    x = a ∨ x = b ∨ x = c := by
  fin_cases a <;> fin_cases b <;> fin_cases c <;> fin_cases x <;> simp_all

/-- If all 8 corners `p + ∑ ε_j v_j` (`ε_j ∈ {0, 1}`) of a translated 3D lattice box lie in a convex
    set `S`, then the entire translated box `p + latticeBox v` lies in `S`. -/
lemma translate_latticeBox_subset_of_corners {S : Set (Fin 3 → ℝ)} (hS : Convex ℝ S)
    (p : Fin 3 → ℝ) (v : Fin 3 → Fin 3 → ℤ)
    (h000 : p ∈ S)
    (h100 : p + toReal (v 0) ∈ S)
    (h010 : p + toReal (v 1) ∈ S)
    (h001 : p + toReal (v 2) ∈ S)
    (h110 : p + toReal (v 0) + toReal (v 1) ∈ S)
    (h101 : p + toReal (v 0) + toReal (v 2) ∈ S)
    (h011 : p + toReal (v 1) + toReal (v 2) ∈ S)
    (h111 : p + toReal (v 0) + toReal (v 1) + toReal (v 2) ∈ S) :
    ∀ b ∈ latticeBox v, p + b ∈ S := by
  rintro b ⟨c, hc, rfl⟩
  have hc0l : 0 ≤ 1 - c 0 := by linarith [(hc 0).2]
  have hc0r : 0 ≤ c 0 := (hc 0).1
  have hc1l : 0 ≤ 1 - c 1 := by linarith [(hc 1).2]
  have hc1r : 0 ≤ c 1 := (hc 1).1
  have hc2l : 0 ≤ 1 - c 2 := by linarith [(hc 2).2]
  have hc2r : 0 ≤ c 2 := (hc 2).1
  -- Interpolate along coordinate 0, then 1, then 2!
  have s00 : p + c 0 • toReal (v 0) ∈ S := by
    have h := hS h000 h100 hc0l hc0r (by ring)
    convert h using 1; ext k; simp; ring
  have s10 : p + c 0 • toReal (v 0) + toReal (v 1) ∈ S := by
    have h := hS h010 h110 hc0l hc0r (by ring)
    convert h using 1; ext k; simp; ring
  have s01 : p + c 0 • toReal (v 0) + toReal (v 2) ∈ S := by
    have h := hS h001 h101 hc0l hc0r (by ring)
    convert h using 1; ext k; simp; ring
  have s11 : p + c 0 • toReal (v 0) + toReal (v 1) + toReal (v 2) ∈ S := by
    have h := hS h011 h111 hc0l hc0r (by ring)
    convert h using 1; ext k; simp; ring
  have t0 : p + c 0 • toReal (v 0) + c 1 • toReal (v 1) ∈ S := by
    have h := hS s00 s10 hc1l hc1r (by ring)
    convert h using 1; ext k; simp; ring
  have t1 : p + c 0 • toReal (v 0) + c 1 • toReal (v 1) + toReal (v 2) ∈ S := by
    have h := hS s01 s11 hc1l hc1r (by ring)
    convert h using 1; ext k; simp; ring
  have u : p + c 0 • toReal (v 0) + c 1 • toReal (v 1) + c 2 • toReal (v 2) ∈ S := by
    have h := hS t0 t1 hc2l hc2r (by ring)
    convert h using 1; ext k; simp; ring
  convert u using 1
  ext k
  simp [Fin.sum_univ_three]
  ring

/-- Local coordinate expansion for an adjacent cone `τ = Σ.adj σ j`:
    expressing the 3 inward edge steps of `τ` in terms of the edge basis of `σ`. -/
lemma adj_cone_data (F : SmoothFan) (σ : F.ConeIdx)
    {j l1 l2 : Fin 3} (hjl1 : j ≠ l1) (hjl2 : j ≠ l2) (hl12 : l1 ≠ l2) :
    let τ := F.adj σ j
    ∃ opp m1 m2 : Fin 3,
      opp ≠ m1 ∧ opp ≠ m2 ∧ m1 ≠ m2 ∧
      F.coneRays τ m1 = F.coneRays σ l1 ∧
      F.coneRays τ m2 = F.coneRays σ l2 ∧
      (∀ l, F.coneRays σ l ≠ F.coneRays τ opp) ∧
      intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ j) = 1 ∧
      F.edgeStep τ opp = -F.edgeStep σ j ∧
      F.edgeStep τ m1 = F.edgeStep σ l1 -
        intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ l1) • F.edgeStep σ j ∧
      F.edgeStep τ m2 = F.edgeStep σ l2 -
        intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ l2) • F.edgeStep σ j := by
  intro τ
  obtain ⟨opp, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ j
  obtain ⟨m1, hm1⟩ := F.adj_shares σ j l1 hjl1.symm
  obtain ⟨m2, hm2⟩ := F.adj_shares σ j l2 hjl2.symm
  have h1 : opp ≠ m1 := fun heq => hopp_ne l1 (heq ▸ hm1).symm
  have h2 : opp ≠ m2 := fun heq => hopp_ne l2 (heq ▸ hm2).symm
  have h12 : m1 ≠ m2 := fun heq => hl12 (F.coneRays_injective σ (by rw [← hm1, ← hm2, heq]))
  have hp_ej : intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ j) = 1 := hopp_pair
  refine ⟨opp, m1, m2, h1, h2, h12, hm1, hm2, hopp_ne, hp_ej, ?_, ?_, ?_⟩
  · -- `edgeStep τ opp = -edgeStep σ j`
    have hexp := F.expand_in_edgeBasis τ (-F.edgeStep σ j)
    have hcoeff : ∀ idx : Fin 3,
        -intPairing (F.ray (F.coneRays τ idx)) (-F.edgeStep σ j) = if idx = opp then 1 else 0 := by
      intro idx
      rcases fin3_exhaust h1 h2 h12 idx with rfl | rfl | rfl
      · simp [intPairing_neg_right, hp_ej]
      · simp [τ, h1.symm, hm1, intPairing_neg_right,
          F.intPairing_coneRay_edgeStep σ l1 j, hjl1.symm]
      · simp [τ, h2.symm, hm2, intPairing_neg_right,
          F.intPairing_coneRay_edgeStep σ l2 j, hjl2.symm]
    symm
    calc -F.edgeStep σ j
        = ∑ idx : Fin 3, (-intPairing (F.ray (F.coneRays τ idx)) (-F.edgeStep σ j)) • F.edgeStep τ idx := hexp
      _ = ∑ idx : Fin 3, (if idx = opp then (1 : ℤ) else 0) • F.edgeStep τ idx :=
            Finset.sum_congr rfl fun idx _ => by rw [hcoeff idx]
      _ = F.edgeStep τ opp := by simp
  · -- `edgeStep τ m1 = edgeStep σ l1 - ⟨w_opp, e_{l1}⟩ • e_j`
    let v1 := F.edgeStep σ l1 - intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ l1) • F.edgeStep σ j
    have hexp := F.expand_in_edgeBasis τ v1
    have hcoeff : ∀ idx : Fin 3,
        -intPairing (F.ray (F.coneRays τ idx)) v1 = if idx = m1 then 1 else 0 := by
      intro idx
      rcases fin3_exhaust h1 h2 h12 idx with rfl | rfl | rfl
      · dsimp only [v1]
        rw [intPairing_sub_right, intPairing_smul_right, hp_ej]
        simp [h1]
      · dsimp only [τ, v1]
        rw [hm1, intPairing_sub_right, intPairing_smul_right,
            F.intPairing_coneRay_edgeStep σ l1 l1, F.intPairing_coneRay_edgeStep σ l1 j]
        simp [hjl1.symm]
      · dsimp only [τ, v1]
        rw [hm2, intPairing_sub_right, intPairing_smul_right,
            F.intPairing_coneRay_edgeStep σ l2 l1, F.intPairing_coneRay_edgeStep σ l2 j]
        simp [h12.symm, hl12.symm, hjl2.symm]
    change F.edgeStep τ m1 = v1
    symm
    calc v1 = ∑ idx : Fin 3, (-intPairing (F.ray (F.coneRays τ idx)) v1) • F.edgeStep τ idx := hexp
      _ = ∑ idx : Fin 3, (if idx = m1 then (1 : ℤ) else 0) • F.edgeStep τ idx :=
            Finset.sum_congr rfl fun idx _ => by rw [hcoeff idx]
      _ = F.edgeStep τ m1 := by simp
  · -- `edgeStep τ m2 = edgeStep σ l2 - ⟨w_opp, e_{l2}⟩ • e_j`
    let v2 := F.edgeStep σ l2 - intPairing (F.ray (F.coneRays τ opp)) (F.edgeStep σ l2) • F.edgeStep σ j
    have hexp := F.expand_in_edgeBasis τ v2
    have hcoeff : ∀ idx : Fin 3,
        -intPairing (F.ray (F.coneRays τ idx)) v2 = if idx = m2 then 1 else 0 := by
      intro idx
      rcases fin3_exhaust h1 h2 h12 idx with rfl | rfl | rfl
      · dsimp only [v2]
        rw [intPairing_sub_right, intPairing_smul_right, hp_ej]
        simp [h2]
      · dsimp only [τ, v2]
        rw [hm1, intPairing_sub_right, intPairing_smul_right,
            F.intPairing_coneRay_edgeStep σ l1 l2, F.intPairing_coneRay_edgeStep σ l1 j]
        simp [h12, hl12, hjl1.symm]
      · dsimp only [τ, v2]
        rw [hm2, intPairing_sub_right, intPairing_smul_right,
            F.intPairing_coneRay_edgeStep σ l2 l2, F.intPairing_coneRay_edgeStep σ l2 j]
        simp [hjl2.symm]
    change F.edgeStep τ m2 = v2
    symm
    calc v2 = ∑ idx : Fin 3, (-intPairing (F.ray (F.coneRays τ idx)) v2) • F.edgeStep τ idx := hexp
      _ = ∑ idx : Fin 3, (if idx = m2 then (1 : ℤ) else 0) • F.edgeStep τ idx :=
            Finset.sum_congr rfl fun idx _ => by rw [hcoeff idx]
      _ = F.edgeStep τ m2 := by simp

/-! ### Step 1: Ordinary 2D corners vs. incident unit triangle -/

/-- For any facet `k` incident to maximal cone `σ` (with other two edge indices `a, b`),
    either `p_σ + e_a + e_b ∈ P`, OR the facet `k` of `P` is a unit triangle with a common
    hypotenuse ray `w_hyp` shared by `adj σ a` and `adj σ b` having local normal `(-b_slope, 1, 1)`. -/
lemma ordinary_corner_or_unit_triangle {F : SmoothFan} (P : SmoothPolytope F)
    (σ : F.ConeIdx) (k a b : Fin 3) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b) :
    toReal (P.vertex σ + F.edgeStep σ a + F.edgeStep σ b) ∈ P.toSet ∨
    (P.edgeLength σ a = 1 ∧ P.edgeLength σ b = 1 ∧
      ∃ w_hyp : F.RayIdx,
        (∃ m : Fin 3, F.coneRays (F.adj σ a) m = w_hyp) ∧
        (∃ m : Fin 3, F.coneRays (F.adj σ b) m = w_hyp) ∧
        (∀ l : Fin 3, F.coneRays σ l ≠ w_hyp) ∧
        intPairing (F.ray w_hyp) (F.edgeStep σ a) = 1 ∧
        intPairing (F.ray w_hyp) (F.edgeStep σ b) = 1) := by
  by_cases hmem : toReal (P.vertex σ + F.edgeStep σ a + F.edgeStep σ b) ∈ P.toSet
  · exact Or.inl hmem
  · right
    -- Inspect adjacent cone `τ_a = adj σ a` and `τ_b = adj σ b`
    obtain ⟨opp_a, mk_a, mb_a, hopp_mk_a, hopp_mb_a, hmk_mb_a, hmk_a, hmb_a, hopp_ne_a,
      hp_ea, _, _, hstep_mb_a⟩ := adj_cone_data F σ hka.symm hab hkb
    obtain ⟨opp_b, mk_b, ma_b, hopp_mk_b, hopp_ma_b, hmk_ma_b, hmk_b, hma_b, hopp_ne_b,
      hp_eb, _, _, hstep_ma_b⟩ := adj_cone_data F σ hkb.symm hab.symm hka
    let τ_a := F.adj σ a
    let τ_b := F.adj σ b
    let w_a := F.coneRays τ_a opp_a
    let w_b := F.coneRays τ_b opp_b
    let γ_a := intPairing (F.ray w_a) (F.edgeStep σ b)
    let γ_b := intPairing (F.ray w_b) (F.edgeStep σ a)
    let ℓ_a := P.edgeLength σ a
    let ℓ_b := P.edgeLength σ b
    have hℓa_pos : 1 ≤ ℓ_a := P.edgeLength_pos σ a
    have hℓb_pos : 1 ≤ ℓ_b := P.edgeLength_pos σ b
    -- First step leaving `τ_a` along facet `k` is `p_σ + (ℓ_a - γ_a) e_a + e_b ∈ P`!
    have hqa_mem : toReal (P.vertex σ + (ℓ_a - γ_a) • F.edgeStep σ a + F.edgeStep σ b) ∈ P.toSet := by
      have h1 := P.first_step_mem τ_a mb_a
      have heq : P.vertex τ_a + F.edgeStep τ_a mb_a
          = P.vertex σ + (ℓ_a - γ_a) • F.edgeStep σ a + F.edgeStep σ b := by
        rw [P.vertex_adj_eq σ a, hstep_mb_a]
        ext idx; simp [ℓ_a, γ_a, w_a]; ring
      rwa [heq] at h1
    -- Its `a`-coordinate is `ℓ_a - γ_a ≥ 0`
    have hga_le : γ_a ≤ ℓ_a := by
      have hpa := hqa_mem (F.coneRays σ a)
      rw [pairing_toReal, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
          P.vertex_tight σ a, F.intPairing_coneRay_edgeStep σ a a,
          F.intPairing_coneRay_edgeStep σ a b, ite_eq_left rfl, ite_eq_right hab] at hpa
      have hz : P.h (F.coneRays σ a) + (ℓ_a - γ_a) * -1 + 0 ≤ P.h (F.coneRays σ a) := by
        exact_mod_cast hpa
      omega
    -- If `ℓ_a - γ_a ≥ 1`, then `(1, 1)` is on the segment `[(0, 1), (ℓ_a - γ_a, 1)] ⊂ P`, contradiction!
    have hga_eq : γ_a = ℓ_a := by
      by_contra hne
      have hr : 1 ≤ ℓ_a - γ_a := by omega
      have hr_r : (1 : ℝ) ≤ ((ℓ_a - γ_a : ℤ) : ℝ) := by exact_mod_cast hr
      have hr_pos : (0 : ℝ) < ((ℓ_a - γ_a : ℤ) : ℝ) := by linarith
      have hcomb : toReal (P.vertex σ + F.edgeStep σ a + F.edgeStep σ b)
          = (1 - ((ℓ_a - γ_a : ℤ) : ℝ)⁻¹) • toReal (P.vertex σ + F.edgeStep σ b)
            + ((ℓ_a - γ_a : ℤ) : ℝ)⁻¹ • toReal (P.vertex σ + (ℓ_a - γ_a) • F.edgeStep σ a + F.edgeStep σ b) := by
        ext idx
        simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
        have hne0 : (ℓ_a : ℝ) - (γ_a : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
        field_simp [hne0]
        ring
      have hmem' : toReal (P.vertex σ + F.edgeStep σ a + F.edgeStep σ b) ∈ P.toSet := by
        rw [hcomb]
        exact P.convex_toSet (P.first_step_mem σ b) hqa_mem
          (by have := inv_le_one_of_one_le₀ hr_r; linarith)
          (inv_nonneg.mpr (le_of_lt hr_pos)) (by ring)
      exact hmem hmem'
    -- Evaluate `w_a` at `P.vertex τ_b = p_σ + ℓ_b e_b` to get `ℓ_b * γ_a ≤ ℓ_a`, hence `ℓ_b = 1`!
    have hwa_at_va : P.h w_a - intPairing (F.ray w_a) (P.vertex σ) = ℓ_a := by
      have ht := P.vertex_tight τ_a opp_a
      rw [P.vertex_adj_eq σ a, intPairing_add_right, intPairing_smul_right] at ht
      change intPairing (F.ray w_a) (P.vertex σ) + ℓ_a * intPairing (F.ray w_a) (F.edgeStep σ a) = P.h w_a at ht
      rw [hp_ea] at ht
      linarith
    have hℓb_eq : ℓ_b = 1 := by
      have hle := P.vertex_le τ_b w_a
      rw [P.vertex_adj_eq σ b, intPairing_add_right, intPairing_smul_right] at hle
      change intPairing (F.ray w_a) (P.vertex σ) + ℓ_b * γ_a ≤ P.h w_a at hle
      have : ℓ_b * ℓ_a ≤ ℓ_a := by rw [← hga_eq]; linarith
      nlinarith
    -- Symmetrically, from `τ_b`, we get `γ_b = ℓ_b` and `ℓ_a = 1`!
    have hqb_mem : toReal (P.vertex σ + (ℓ_b - γ_b) • F.edgeStep σ b + F.edgeStep σ a) ∈ P.toSet := by
      have h1 := P.first_step_mem τ_b ma_b
      have heq : P.vertex τ_b + F.edgeStep τ_b ma_b
          = P.vertex σ + (ℓ_b - γ_b) • F.edgeStep σ b + F.edgeStep σ a := by
        rw [P.vertex_adj_eq σ b, hstep_ma_b]
        ext idx; simp [ℓ_b, γ_b, w_b]; ring
      rwa [heq] at h1
    have hgb_le : γ_b ≤ ℓ_b := by
      have hpb := hqb_mem (F.coneRays σ b)
      rw [pairing_toReal, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
          P.vertex_tight σ b, F.intPairing_coneRay_edgeStep σ b b,
          F.intPairing_coneRay_edgeStep σ b a, ite_eq_left rfl, ite_eq_right hab.symm] at hpb
      have hz : P.h (F.coneRays σ b) + (ℓ_b - γ_b) * -1 + 0 ≤ P.h (F.coneRays σ b) := by
        exact_mod_cast hpb
      omega
    have hgb_eq : γ_b = ℓ_b := by
      by_contra hne
      have hr : 1 ≤ ℓ_b - γ_b := by omega
      have hr_r : (1 : ℝ) ≤ ((ℓ_b - γ_b : ℤ) : ℝ) := by exact_mod_cast hr
      have hr_pos : (0 : ℝ) < ((ℓ_b - γ_b : ℤ) : ℝ) := by linarith
      have hcomb : toReal (P.vertex σ + F.edgeStep σ a + F.edgeStep σ b)
          = (1 - ((ℓ_b - γ_b : ℤ) : ℝ)⁻¹) • toReal (P.vertex σ + F.edgeStep σ a)
            + ((ℓ_b - γ_b : ℤ) : ℝ)⁻¹ • toReal (P.vertex σ + (ℓ_b - γ_b) • F.edgeStep σ b + F.edgeStep σ a) := by
        ext idx
        simp only [toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_sub]
        have hne0 : (ℓ_b : ℝ) - (γ_b : ℝ) ≠ 0 := by exact_mod_cast ne_of_gt hr_pos
        field_simp [hne0]
        ring
      have hmem' : toReal (P.vertex σ + F.edgeStep σ a + F.edgeStep σ b) ∈ P.toSet := by
        rw [hcomb]
        exact P.convex_toSet (P.first_step_mem σ a) hqb_mem
          (by have := inv_le_one_of_one_le₀ hr_r; linarith)
          (inv_nonneg.mpr (le_of_lt hr_pos)) (by ring)
      exact hmem hmem'
    have hwb_at_vb : P.h w_b - intPairing (F.ray w_b) (P.vertex σ) = ℓ_b := by
      have ht := P.vertex_tight τ_b opp_b
      rw [P.vertex_adj_eq σ b, intPairing_add_right, intPairing_smul_right] at ht
      change intPairing (F.ray w_b) (P.vertex σ) + ℓ_b * intPairing (F.ray w_b) (F.edgeStep σ b) = P.h w_b at ht
      rw [hp_eb] at ht
      linarith
    have hℓa_eq : ℓ_a = 1 := by
      have hle := P.vertex_le τ_a w_b
      rw [P.vertex_adj_eq σ a, intPairing_add_right, intPairing_smul_right] at hle
      change intPairing (F.ray w_b) (P.vertex σ) + ℓ_a * γ_b ≤ P.h w_b at hle
      have : ℓ_a * ℓ_b ≤ ℓ_b := by rw [← hgb_eq]; linarith
      nlinarith
    -- Finally, `w_a` is tight at `P.vertex τ_b`, so by `P.vertex_strict`, `w_a` is ALSO a ray of `τ_b`!
    have hwa_in_τb : ∃ m : Fin 3, F.coneRays τ_b m = w_a := by
      by_contra hnot
      push Not at hnot
      have hlt := P.vertex_strict τ_b w_a hnot
      rw [P.vertex_adj_eq σ b, intPairing_add_right, intPairing_smul_right] at hlt
      change intPairing (F.ray w_a) (P.vertex σ) + ℓ_b * γ_a < P.h w_a at hlt
      rw [hℓb_eq, hga_eq, hℓa_eq] at hlt
      linarith
    refine ⟨hℓa_eq, hℓb_eq, w_a, ⟨opp_a, rfl⟩, hwa_in_τb, hopp_ne_a, hp_ea, ?_⟩
    rw [← hℓa_eq]; exact hga_eq


end CommonFan
