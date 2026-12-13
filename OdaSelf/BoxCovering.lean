/-
  OdaSelf/BoxCovering.lean
  Section 2 of R160 ("Covering by averages of lattice boxes"):
  Proof of Lemma 2:
    Let B_j = ∑_{i ∈ I_j} [0, v_i] in ℝ^d, where each (v_i)_{i ∈ I_j} is a real basis
    consisting of vectors in ℤ^d. If λ_j ≥ 0 and ∑_j λ_j = 1, then
      ∑_j λ_j B_j + ℤ^d = ℝ^d.
-/
import OdaSelf.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

noncomputable section

open scoped BigOperators Matrix

namespace OdaSelf

namespace BoxCovering

/-- Helper: continuity of a finite sum of continuous functions. -/
lemma continuous_fsum {α β ι : Type*} [TopologicalSpace α] [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] (s : Finset ι) (f : ι → α → β)
    (hf : ∀ i ∈ s, Continuous (f i)) : Continuous (fun a => ∑ i ∈ s, f i a) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using continuous_const
  | insert a s ha ih =>
      have : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [this]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Helper: limit of a finite sum of convergent sequences. -/
lemma tendsto_fsum {α β ι : Type*} [TopologicalSpace β]
    [AddCommMonoid β] [ContinuousAdd β] {l : Filter α} (s : Finset ι)
    (f : ι → α → β) (lim : ι → β) (hf : ∀ i ∈ s, Filter.Tendsto (f i) l (nhds (lim i))) :
    Filter.Tendsto (fun a => ∑ i ∈ s, f i a) l (nhds (∑ i ∈ s, lim i)) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using tendsto_const_nhds
  | insert a s ha ih =>
      have h1 : (fun x => ∑ i ∈ insert a s, f i x) = fun x => f a x + ∑ i ∈ s, f i x := by
        ext x; exact Finset.sum_insert ha
      rw [h1, Finset.sum_insert ha]
      exact (hf a (Finset.mem_insert_self a s)).add
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

/-- Rank-1 matrix determinant lemma: `det (1 + vecMulVec a b) = 1 + b ⬝ᵥ a`. -/
lemma det_one_add_vecMulVec {d : ℕ} (a b : Fin d → ℝ) :
    (1 + Matrix.vecMulVec a b).det = 1 + dotProduct b a := by
  let A : Matrix (Fin d) (Fin 1) ℝ := Matrix.of (fun i _ => a i)
  let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of (fun _ j => b j)
  have hAB : A * B = Matrix.vecMulVec a b := by
    ext i j
    simp [A, B, Matrix.mul_apply, Matrix.vecMulVec_apply]
  have hBA : B * A = Matrix.of (fun _ _ => dotProduct b a) := by
    ext i j
    simp [A, B, Matrix.mul_apply, dotProduct]
  rw [← hAB, Matrix.det_one_add_mul_comm, hBA]
  simp [Matrix.det_fin_one]

/-- Positive semidefiniteness of a nonnegative-weighted sum of rank-1 outer products. -/
lemma posSemidef_sum_vecMulVec {d : ℕ} {ι : Type*} (s : Finset ι)
    (c : ι → ℝ) (hc : ∀ i ∈ s, 0 ≤ c i) (u : ι → Fin d → ℝ) :
    (∑ i ∈ s, c i • Matrix.vecMulVec (u i) (u i)).PosSemidef := by
  classical
  induction s using Finset.induction_on with
  | empty =>
      simpa using Matrix.PosSemidef.zero
  | insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have h1 : (c a • Matrix.vecMulVec (u a) (u a)).PosSemidef := by
        have hvv : (Matrix.vecMulVec (u a) (u a)).PosSemidef := by
          have : Matrix.vecMulVec (u a) (u a)
              = (Matrix.of (fun i (_ : Fin 1) => u a i)) *
                (Matrix.of (fun i (_ : Fin 1) => u a i))ᴴ := by
            ext i j; simp [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.conjTranspose_apply]
          rw [this]
          exact Matrix.posSemidef_self_mul_conjTranspose _
        exact hvv.smul (hc a (Finset.mem_insert_self a s))
      exact h1.add (ih (fun i hi => hc i (Finset.mem_insert_of_mem hi)))

/-- If `P` is positive definite and `Q` is positive semidefinite, then `det P ≤ det (P + Q)`. -/
lemma det_le_det_add_of_posDef_posSemidef {d : ℕ} {P Q : Matrix (Fin d) (Fin d) ℝ}
    (hP : P.PosDef) (hQ : Q.PosSemidef) : P.det ≤ (P + Q).det := by
  -- Use spectral theorem `P = U * diag(λ) * Uᴴ` with `λ_i > 0`; set `R = U * diag(√λ)`.
  let U : Matrix (Fin d) (Fin d) ℝ := (hP.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  let s : Fin d → ℝ := fun i => Real.sqrt (hP.isHermitian.eigenvalues i)
  have heig_pos : ∀ i, 0 < hP.isHermitian.eigenvalues i := fun i => hP.eigenvalues_pos i
  let R : Matrix (Fin d) (Fin d) ℝ := U * Matrix.diagonal s
  have hRR : R * Rᴴ = P := by
    have hspec := hP.isHermitian.spectral_theorem
    have hdiag_sq : Matrix.diagonal s * (Matrix.diagonal s)ᴴ = Matrix.diagonal (hP.isHermitian.eigenvalues) := by
      ext i j
      by_cases hij : i = j
      · subst hij
        simp [s, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply,
              Real.mul_self_sqrt (le_of_lt (heig_pos i))]
      · simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.conjTranspose_apply, hij]
    calc R * Rᴴ = U * (Matrix.diagonal s * (Matrix.diagonal s)ᴴ) * Uᴴ := by
            dsimp [R]
            rw [Matrix.conjTranspose_mul, Matrix.mul_assoc, Matrix.mul_assoc, Matrix.mul_assoc]
      _ = U * Matrix.diagonal (hP.isHermitian.eigenvalues) * Uᴴ := by rw [hdiag_sq]
      _ = P := by
            simpa [U, Unitary.conjStarAlgAut_apply, Function.comp_def, Matrix.star_eq_conjTranspose] using hspec.symm
  have hRdet_ne : R.det ≠ 0 := by
    intro h0
    have hPdet : P.det = 0 := by
      rw [← hRR, Matrix.det_mul, h0, zero_mul]
    exact ne_of_gt hP.det_pos hPdet
  have hRinv : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R (isUnit_iff_ne_zero.mpr hRdet_ne)
  have hRinv' : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R (isUnit_iff_ne_zero.mpr hRdet_ne)
  have hRinvH : Rᴴ * (R⁻¹)ᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hRinv, Matrix.conjTranspose_one]
  have hRinvH' : (R⁻¹)ᴴ * Rᴴ = 1 := by
    rw [← Matrix.conjTranspose_mul, hRinv', Matrix.conjTranspose_one]
  let M : Matrix (Fin d) (Fin d) ℝ := R⁻¹ * Q * (R⁻¹)ᴴ
  have hM : M.PosSemidef := by
    have hEq : M = ((R⁻¹)ᴴ)ᴴ * Q * (R⁻¹)ᴴ := by simp [M]
    rw [hEq]
    exact hQ.conjTranspose_mul_mul_same (R⁻¹)ᴴ
  have hfact : P + Q = R * (1 + M) * Rᴴ := by
    symm
    calc R * (1 + M) * Rᴴ
        = R * Rᴴ + R * (R⁻¹ * Q * (R⁻¹)ᴴ) * Rᴴ := by
            simp [M, mul_add, add_mul, Matrix.mul_assoc]
      _ = P + (R * R⁻¹) * Q * ((R⁻¹)ᴴ * Rᴴ) := by
            rw [hRR]; simp [Matrix.mul_assoc]
      _ = P + Q := by rw [hRinv', hRinvH']; simp
  have h1M_det : (1 : ℝ) ≤ (1 + M).det := by
    have hMh := hM.isHermitian
    have h1Mh : (1 + M).IsHermitian := Matrix.isHermitian_one.add hMh
    rw [h1Mh.det_eq_prod_eigenvalues]
    have heig_ge1 : ∀ i : Fin d, (1 : ℝ) ≤ h1Mh.eigenvalues i := by
      intro i
      have heig := h1Mh.eigenvalues_eq i
      have hnorm : dotProduct (star (h1Mh.eigenvectorBasis i : Fin d → ℝ)) (h1Mh.eigenvectorBasis i : Fin d → ℝ) = 1 := by
        have h1 : inner ℝ (h1Mh.eigenvectorBasis i) (h1Mh.eigenvectorBasis i) = 1 := by
          rw [real_inner_self_eq_norm_sq, h1Mh.eigenvectorBasis.orthonormal.1 i, one_pow]
        rw [EuclideanSpace.inner_eq_star_dotProduct] at h1
        simpa [dotProduct_comm] using h1
      have hMquad : 0 ≤ dotProduct (star (h1Mh.eigenvectorBasis i : Fin d → ℝ)) (M *ᵥ (h1Mh.eigenvectorBasis i : Fin d → ℝ)) :=
        hM.dotProduct_mulVec_nonneg (h1Mh.eigenvectorBasis i : Fin d → ℝ)
      have hsplit : dotProduct (star (h1Mh.eigenvectorBasis i : Fin d → ℝ)) ((1 + M) *ᵥ (h1Mh.eigenvectorBasis i : Fin d → ℝ))
          = 1 + dotProduct (star (h1Mh.eigenvectorBasis i : Fin d → ℝ)) (M *ᵥ (h1Mh.eigenvectorBasis i : Fin d → ℝ)) := by
        rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, hnorm]
      simp only [RCLike.re_to_real] at heig
      linarith
    have hprod_ge1 : ∀ s : Finset (Fin d), (1 : ℝ) ≤ ∏ i ∈ s, h1Mh.eigenvalues i := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
          rw [Finset.prod_insert ha]
          exact one_le_mul_of_one_le_of_one_le (heig_ge1 a) ih
    exact hprod_ge1 Finset.univ
  rw [hfact, Matrix.det_mul, Matrix.det_mul]
  have hPeq : R.det * Rᴴ.det = P.det := by rw [← Matrix.det_mul, hRR]
  have hPpos : 0 ≤ P.det := le_of_lt hP.det_pos
  calc P.det = P.det * 1 := (mul_one _).symm
    _ ≤ P.det * (1 + M).det := mul_le_mul_of_nonneg_left h1M_det hPpos
    _ = R.det * (1 + M).det * Rᴴ.det := by rw [← hPeq]; ring

/-- Factorization of a basis block `∑_k c_k u_k u_kᵀ = Uᵀ * diag(c) * U`. -/
lemma sum_vecMulVec_eq_transpose_mul_diag_mul {d : ℕ} (u : Fin d → Fin d → ℝ) (c : Fin d → ℝ) :
    (∑ k : Fin d, c k • Matrix.vecMulVec (u k) (u k))
      = (Matrix.of u)ᵀ * Matrix.diagonal c * (Matrix.of u) := by
  ext a b
  simp [Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vecMulVec_apply,
        Finset.sum_apply, mul_assoc, mul_left_comm, mul_comm]

/-- A basis block with strictly positive weights is positive definite and has explicit determinant. -/
lemma posDef_and_det_basis_block {d : ℕ} (u : Fin d → Fin d → ℝ) (c : Fin d → ℝ)
    (hdet : (Matrix.of u).det ≠ 0) (hc : ∀ k, 0 < c k) :
    (∑ k : Fin d, c k • Matrix.vecMulVec (u k) (u k)).PosDef ∧
    (∑ k : Fin d, c k • Matrix.vecMulVec (u k) (u k)).det
      = (Matrix.of u).det ^ 2 * ∏ k : Fin d, c k := by
  rw [sum_vecMulVec_eq_transpose_mul_diag_mul]
  have hD : (Matrix.diagonal c).PosDef := Matrix.PosDef.diagonal hc
  have hU_inj : Function.Injective (Matrix.of u).mulVec := by
    intro x y hxy
    have hunit : IsUnit (Matrix.of u).det := isUnit_iff_ne_zero.mpr hdet
    have hinv := Matrix.nonsing_inv_mul (Matrix.of u) hunit
    calc x = 1 *ᵥ x := (Matrix.one_mulVec x).symm
      _ = ((Matrix.of u)⁻¹ * (Matrix.of u)) *ᵥ x := by rw [hinv]
      _ = (Matrix.of u)⁻¹ *ᵥ ((Matrix.of u) *ᵥ x) := by rw [Matrix.mulVec_mulVec]
      _ = (Matrix.of u)⁻¹ *ᵥ ((Matrix.of u) *ᵥ y) := by rw [hxy]
      _ = ((Matrix.of u)⁻¹ * (Matrix.of u)) *ᵥ y := by rw [← Matrix.mulVec_mulVec]
      _ = 1 *ᵥ y := by rw [hinv]
      _ = y := Matrix.one_mulVec y
  have hPD : ((Matrix.of u)ᵀ * Matrix.diagonal c * (Matrix.of u)).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hD.conjTranspose_mul_mul_same hU_inj
  refine ⟨hPD, ?_⟩
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal]
  ring

/-- Coercivity of a positive definite quadratic form on `ℝ^d`: `∃ c > 0, ∀ y, c * ‖y‖² ≤ yᵀ B y`. -/
lemma posDef_exists_lower_bound {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef) :
    ∃ c > 0, ∀ y : Fin d → ℝ, c * ‖y‖ ^ 2 ≤ dotProduct y (B *ᵥ y) := by
  by_cases hd : d = 0
  · subst hd
    refine ⟨1, one_pos, fun y => ?_⟩
    have hy : y = 0 := Subsingleton.elim y 0
    simp [hy]
  haveI : Nonempty (Fin d) := ⟨⟨0, Nat.pos_of_ne_zero hd⟩⟩
  let S : Set (Fin d → ℝ) := Metric.sphere 0 1
  have hS_comp : IsCompact S := isCompact_sphere 0 1
  have hS_ne : S.Nonempty := by
    refine ⟨Pi.single ⟨0, Nat.pos_of_ne_zero hd⟩ 1, ?_⟩
    simp [S, Metric.mem_sphere, Pi.norm_single]
  have hcont : Continuous (fun y : Fin d → ℝ => dotProduct y (B *ᵥ y)) := by
    have hmul : ∀ i : Fin d, Continuous (fun y : Fin d → ℝ => (B *ᵥ y) i) := fun i => by
      simp only [Matrix.mulVec, dotProduct]
      exact continuous_fsum _ _ fun j _ => continuous_const.mul (continuous_apply j)
    simp only [dotProduct]
    exact continuous_fsum _ _ fun i _ => (continuous_apply i).mul (hmul i)
  obtain ⟨y0, hy0S, hy0min⟩ := hS_comp.exists_isMinOn hS_ne hcont.continuousOn
  have hy0_ne : y0 ≠ 0 := by
    intro h0
    have : (1 : ℝ) = 0 := by simpa [S, Metric.mem_sphere, h0] using hy0S
    norm_num at this
  have hc_pos : 0 < dotProduct y0 (B *ᵥ y0) := by
    simpa using hB.dotProduct_mulVec_pos hy0_ne
  refine ⟨dotProduct y0 (B *ᵥ y0), hc_pos, fun y => ?_⟩
  by_cases hy : y = 0
  · simp [hy]
  have hny : 0 < ‖y‖ := norm_pos_iff.mpr hy
  let u : Fin d → ℝ := (‖y‖⁻¹) • y
  have huS : u ∈ S := by
    simp [S, Metric.mem_sphere, u, norm_smul, abs_of_pos (inv_pos.mpr hny), inv_mul_cancel₀ (ne_of_gt hny)]
  have hle : dotProduct y0 (B *ᵥ y0) ≤ dotProduct u (B *ᵥ u) := hy0min huS
  have hscale : dotProduct u (B *ᵥ u) = (‖y‖ ^ 2)⁻¹ * dotProduct y (B *ᵥ y) := by
    simp only [u, Matrix.mulVec_smul, dotProduct_smul, smul_dotProduct, smul_eq_mul]
    ring
  rw [hscale] at hle
  have hny2 : 0 < ‖y‖ ^ 2 := sq_pos_of_pos hny
  have hmul_le := mul_le_mul_of_nonneg_right hle (le_of_lt hny2)
  have hcancel : (‖y‖ ^ 2)⁻¹ * dotProduct y (B *ᵥ y) * ‖y‖ ^ 2 = dotProduct y (B *ᵥ y) := by
    field_simp [ne_of_gt hny2]
  linarith

/-- Existence of a lattice point `m ∈ ℤ^d` closest to `x ∈ ℝ^d` in a positive definite metric `B`. -/
lemma exists_closest_lattice_point {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ} (hB : B.PosDef)
    (x : Fin d → ℝ) :
    ∃ m : Fin d → ℤ, ∀ m' : Fin d → ℤ,
      dotProduct (x - toReal m) (B *ᵥ (x - toReal m))
        ≤ dotProduct (x - toReal m') (B *ᵥ (x - toReal m')) := by
  let q : (Fin d → ℤ) → ℝ := fun m => dotProduct (x - toReal m) (B *ᵥ (x - toReal m))
  obtain ⟨c, hc, hlb⟩ := posDef_exists_lower_bound hB
  let R : ℤ := ⌈‖x‖ + Real.sqrt (max (q 0) 0 / c)⌉ + 1
  let box : Finset (Fin d → ℤ) := Fintype.piFinset fun _ : Fin d => Finset.Icc (-R) R
  have h0_mem : (0 : Fin d → ℤ) ∈ box := by
    simp only [box, Fintype.mem_piFinset, Finset.mem_Icc, Pi.zero_apply]
    intro k
    have hRpos : (0 : ℤ) ≤ R := by
      have : (0 : ℝ) ≤ ‖x‖ + Real.sqrt (max (q 0) 0 / c) := by positivity
      have hceil : (0 : ℤ) ≤ ⌈‖x‖ + Real.sqrt (max (q 0) 0 / c)⌉ := Int.ceil_nonneg this
      omega
    exact ⟨by omega, hRpos⟩
  obtain ⟨m, hm_mem, hm_min⟩ := box.exists_min_image q ⟨0, h0_mem⟩
  refine ⟨m, fun m' => ?_⟩
  by_cases hmem : m' ∈ box
  · exact hm_min m' hmem
  · -- Outside `box`, `q m' ≥ q 0 ≥ q m`!
    have hqm_le_q0 : q m ≤ q 0 := hm_min 0 h0_mem
    have hq0_le_qm' : q 0 ≤ q m' := by
      by_contra hlt
      push_neg at hlt
      have hle_norm : c * ‖x - toReal m'‖ ^ 2 ≤ q m' := hlb (x - toReal m')
      have hq0_nonneg : 0 ≤ q 0 := by
        have := hlb (x - toReal 0)
        have hsq : 0 ≤ c * ‖x - toReal 0‖ ^ 2 := by positivity
        linarith
      have hnorm_sq : ‖x - toReal m'‖ ^ 2 ≤ max (q 0) 0 / c := by
        rw [le_div_iff₀ hc]
        have : q m' ≤ max (q 0) 0 := le_trans (le_of_lt hlt) (le_max_left _ _)
        linarith
      have hnorm : ‖x - toReal m'‖ ≤ Real.sqrt (max (q 0) 0 / c) := by
        rw [← Real.sqrt_sq (norm_nonneg _)]
        exact Real.sqrt_le_sqrt hnorm_sq
      have hm'_norm : ‖toReal m'‖ ≤ ‖x‖ + Real.sqrt (max (q 0) 0 / c) := by
        have htri : ‖toReal m'‖ ≤ ‖x‖ + ‖x - toReal m'‖ := by
          have hsub : toReal m' = x - (x - toReal m') := by ext k; simp
          conv_lhs => rw [hsub]
          exact norm_sub_le _ _
        linarith
      apply hmem
      simp only [box, Fintype.mem_piFinset, Finset.mem_Icc]
      intro k
      have hk : |(m' k : ℝ)| ≤ ‖toReal m'‖ := by
        simpa [toReal, Real.norm_eq_abs] using norm_le_pi_norm (toReal m') k
      have hkR : |(m' k : ℝ)| ≤ (R : ℝ) := by
        have hceil : ‖x‖ + Real.sqrt (max (q 0) 0 / c) ≤ (⌈‖x‖ + Real.sqrt (max (q 0) 0 / c)⌉ : ℝ) :=
          Int.le_ceil _
        have : (⌈‖x‖ + Real.sqrt (max (q 0) 0 / c)⌉ : ℝ) ≤ (R : ℝ) := by
          dsimp [R]; push_cast; linarith
        linarith
      rw [abs_le] at hkR
      exact ⟨by exact_mod_cast hkR.1, by exact_mod_cast hkR.2⟩
    exact le_trans hqm_le_q0 hq0_le_qm'

/-- Voronoi comparison for a closest lattice point `m` in symmetric metric `B`:
    for any `v ∈ ℤ^d`, `|vᵀ B (x - m)| ≤ (1/2) vᵀ B v`. -/
lemma closest_lattice_point_abs_le {d : ℕ} {B : Matrix (Fin d) (Fin d) ℝ}
    (hBsym : B.IsHermitian) {x : Fin d → ℝ} {m : Fin d → ℤ}
    (hm : ∀ m' : Fin d → ℤ,
      dotProduct (x - toReal m) (B *ᵥ (x - toReal m))
        ≤ dotProduct (x - toReal m') (B *ᵥ (x - toReal m')))
    (v : Fin d → ℤ) :
    |dotProduct (toReal v) (B *ᵥ (x - toReal m))|
      ≤ (1 / 2 : ℝ) * dotProduct (toReal v) (B *ᵥ toReal v) := by
  set r := x - toReal m
  set u := toReal v
  have hsym_dot : ∀ a b : Fin d → ℝ, dotProduct a (B *ᵥ b) = dotProduct b (B *ᵥ a) := by
    intro a b
    have hBT : Bᵀ = B := by simpa [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial] using hBsym
    calc dotProduct a (B *ᵥ b) = dotProduct (a ᵥ* B) b := Matrix.dotProduct_mulVec a B b
      _ = dotProduct (Bᵀ *ᵥ a) b := by rw [← Matrix.mulVec_transpose]
      _ = dotProduct (B *ᵥ a) b := by rw [hBT]
      _ = dotProduct b (B *ᵥ a) := dotProduct_comm _ _
  have hplus := hm (m + v)
  have hminus := hm (m - v)
  have hp_eq : x - toReal (m + v) = r - u := by simp [r, u, sub_sub]
  have hm_eq : x - toReal (m - v) = r + u := by simp [r, u, sub_sub_eq_add_sub, add_comm, sub_eq_add_neg]; abel
  rw [hp_eq] at hplus
  rw [hm_eq] at hminus
  have hexp_sub : dotProduct (r - u) (B *ᵥ (r - u))
      = dotProduct r (B *ᵥ r) - 2 * dotProduct u (B *ᵥ r) + dotProduct u (B *ᵥ u) := by
    simp only [Matrix.mulVec_sub, sub_dotProduct, dotProduct_sub]
    rw [hsym_dot r u]
    ring
  have hexp_add : dotProduct (r + u) (B *ᵥ (r + u))
      = dotProduct r (B *ᵥ r) + 2 * dotProduct u (B *ᵥ r) + dotProduct u (B *ᵥ u) := by
    simp only [Matrix.mulVec_add, add_dotProduct, dotProduct_add]
    rw [hsym_dot r u]
    ring
  rw [hexp_sub] at hplus
  rw [hexp_add] at hminus
  rw [abs_le]
  constructor <;> linarith

end BoxCovering

/-- **Lemma 1 of R160 (Covering by averages of lattice boxes)**:
    Let `B_j = ∑_{k=1}^d [0, v_{j,k}]` in `ℝ^d`, where each `(v_{j,k})_k` is a real basis
    consisting of integer vectors in `ℤ^d`. If `λ_j ≥ 0` and `∑_j λ_j = 1`, then
    every `x ∈ ℝ^d` can be written as `∑_j λ_j b_j + m` with `b_j ∈ B_j` and `m ∈ ℤ^d`. -/
theorem box_average_covers {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → Fin d → Fin d → ℤ)
    (hbasis : ∀ j : J, (Matrix.of (fun k l => (v j k l : ℝ))).det ≠ 0)
    (lam : J → ℝ) (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : J, lam j = 1) :
    ∀ x : Fin d → ℝ, ∃ m : Fin d → ℤ, ∃ b : J → (Fin d → ℝ),
      (∀ j, b j ∈ latticeBox (v j)) ∧ (∑ j : J, lam j • b j) + toReal m = x := by
  classical
  -- Step 1: Discard zero weights; form active index set `Jpos` and flattened index `I = Jpos × Fin d`.
  let Jpos := {j : J // 0 < lam j}
  have hJpos_ne : Nonempty Jpos := by
    by_contra hne
    rw [not_nonempty_iff] at hne
    have hzero : ∀ j : J, lam j = 0 := fun j =>
      le_antisymm (not_lt.mp fun hlt => hne.false ⟨j, hlt⟩) (hlam_nonneg j)
    have : (∑ j : J, lam j) = 0 := Finset.sum_eq_zero fun j _ => hzero j
    linarith
  have hsum_pos : ∑ j : Jpos, lam j.1 = 1 := by
    rw [← hlam_sum]
    have h1 : (∑ j : Jpos, lam j.1) = ∑ j ∈ Finset.univ.filter (fun j : J => 0 < lam j), lam j :=
      (Finset.sum_subtype (Finset.univ.filter (fun j : J => 0 < lam j))
        (by intro j; simp) lam).symm
    rw [h1]
    exact Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
      exact le_antisymm hnot (hlam_nonneg j)
  let I := Jpos × Fin d
  let w : I → ℝ := fun i => lam i.1.1
  let u : I → Fin d → ℝ := fun i => toReal (v i.1.1 i.2)
  have hw_pos : ∀ i : I, 0 < w i := fun i => i.1.2
  -- Step 2: Define `A(t) = ∑_i exp(t_i) u_i u_iᵀ` and `F(t) = log det A(t) - ∑_i w_i t_i`.
  let A : (I → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun t => ∑ i : I, Real.exp (t i) • Matrix.vecMulVec (u i) (u i)
  let F : (I → ℝ) → ℝ := fun t => Real.log (A t).det - ∑ i : I, w i * t i
  -- Basis block splitting for any `j : Jpos`
  have hA_split : ∀ (t : I → ℝ) (j : Jpos),
      A t = (∑ k : Fin d, Real.exp (t (j, k)) • Matrix.vecMulVec (u (j, k)) (u (j, k)))
          + (∑ i ∈ Finset.univ.filter (fun i : I => i.1 ≠ j),
              Real.exp (t i) • Matrix.vecMulVec (u i) (u i)) := by
    intro t j
    dsimp [A]
    rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun i : I => i.1 = j)]
    congr 1
    refine Finset.sum_bij (fun (i : I) _ => i.2) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_univ _
    · intro i1 h1 i2 h2 heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
      exact Prod.ext (h1.trans h2.symm) heq
    · intro k _
      exact ⟨(j, k), by simp, rfl⟩
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
      cases i with | mk j' k => simp only at hi; subst hi; rfl
  -- `A(t)` is positive definite for every `t`
  have hA_posDef : ∀ t : I → ℝ, (A t).PosDef := by
    intro t
    obtain ⟨j0⟩ := hJpos_ne
    rw [hA_split t j0]
    have hblk := (BoxCovering.posDef_and_det_basis_block (fun k => u (j0, k))
      (fun k => Real.exp (t (j0, k))) (hbasis j0.1) (fun k => Real.exp_pos _)).1
    have hrem := BoxCovering.posSemidef_sum_vecMulVec
      (Finset.univ.filter (fun i : I => i.1 ≠ j0))
      (fun i => Real.exp (t i)) (fun i _ => le_of_lt (Real.exp_pos _)) u
    exact hblk.add_posSemidef hrem
  -- Step 3: `F(t) ≥ 0` for every `t`
  have hF_nonneg : ∀ t : I → ℝ, 0 ≤ F t := by
    intro t
    have hlog_ge : ∀ j : Jpos, ∑ k : Fin d, t (j, k) ≤ Real.log (A t).det := by
      intro j
      have hcast_det : (Matrix.of (fun k l => (v j.1 k l : ℝ))).det
          = ((Matrix.of (fun k l => v j.1 k l)).det : ℝ) := by
        have hm : Matrix.of (fun k l => (v j.1 k l : ℝ))
            = (Matrix.of (fun k l => v j.1 k l)).map (Int.castRingHom ℝ) := by
          ext k l; rfl
        rw [hm]
        exact ((Int.castRingHom ℝ).map_det (Matrix.of (fun k l => v j.1 k l))).symm
      have hdet_int_ne : (Matrix.of (fun k l => v j.1 k l)).det ≠ 0 := by
        intro h0
        apply hbasis j.1
        rw [hcast_det, h0, Int.cast_zero]
      have hdet_sq_ge_one : (1 : ℝ) ≤ (Matrix.of (fun k l => (v j.1 k l : ℝ))).det ^ 2 := by
        rw [hcast_det]
        have habs : (1 : ℤ) ≤ |(Matrix.of (fun k l => v j.1 k l)).det| :=
          Int.one_le_abs hdet_int_ne
        have hsq_int : (1 : ℤ) ≤ (Matrix.of (fun k l => v j.1 k l)).det ^ 2 := by
          nlinarith [sq_abs (Matrix.of (fun k l => v j.1 k l)).det]
        exact_mod_cast hsq_int
      have hblk := BoxCovering.posDef_and_det_basis_block (fun k => u (j, k))
        (fun k => Real.exp (t (j, k))) (hbasis j.1) (fun k => Real.exp_pos _)
      have hrem := BoxCovering.posSemidef_sum_vecMulVec
        (Finset.univ.filter (fun i : I => i.1 ≠ j))
        (fun i => Real.exp (t i)) (fun i _ => le_of_lt (Real.exp_pos _)) u
      have hdet_ge : Real.exp (∑ k : Fin d, t (j, k)) ≤ (A t).det := by
        calc Real.exp (∑ k : Fin d, t (j, k))
            = ∏ k : Fin d, Real.exp (t (j, k)) := Real.exp_sum _ _
          _ ≤ (Matrix.of (fun k => u (j, k))).det ^ 2 * ∏ k : Fin d, Real.exp (t (j, k)) := by
              have hprod_pos : 0 ≤ ∏ k : Fin d, Real.exp (t (j, k)) :=
                Finset.prod_nonneg fun k _ => le_of_lt (Real.exp_pos _)
              have hu_eq : Matrix.of (fun k => u (j, k)) = Matrix.of (fun k l => (v j.1 k l : ℝ)) := rfl
              rw [hu_eq]
              nlinarith
          _ = (∑ k : Fin d, Real.exp (t (j, k)) • Matrix.vecMulVec (u (j, k)) (u (j, k))).det :=
              hblk.2.symm
          _ ≤ (A t).det := by
              rw [hA_split t j]
              exact BoxCovering.det_le_det_add_of_posDef_posSemidef hblk.1 hrem
      have hlog := Real.log_le_log (Real.exp_pos _) hdet_ge
      rwa [Real.log_exp] at hlog
    have hsum_ineq : ∑ i : I, w i * t i ≤ Real.log (A t).det := by
      calc ∑ i : I, w i * t i
          = ∑ j : Jpos, ∑ k : Fin d, lam j.1 * t (j, k) := by
              rw [Fintype.sum_prod_type]
        _ = ∑ j : Jpos, lam j.1 * (∑ k : Fin d, t (j, k)) := by
              refine Finset.sum_congr rfl fun j _ => ?_
              rw [Finset.mul_sum]
        _ ≤ ∑ j : Jpos, lam j.1 * Real.log (A t).det :=
              Finset.sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (hlog_ge j) (le_of_lt j.2)
        _ = (∑ j : Jpos, lam j.1) * Real.log (A t).det := (Finset.sum_mul _ _ _).symm
        _ = Real.log (A t).det := by rw [hsum_pos, one_mul]
    dsimp [F]; linarith
  -- Continuity of `A` and `F`
  have hA_cont : Continuous A := by
    refine BoxCovering.continuous_fsum _ _ fun i _ => ?_
    exact (Real.continuous_exp.comp (continuous_apply i)).smul continuous_const
  have hF_cont : Continuous F := by
    have hdet_cont : Continuous (fun t => (A t).det) :=
      (continuous_id.matrix_det).comp hA_cont
    have hlog_cont : Continuous (fun t => Real.log (A t).det) :=
      Continuous.log hdet_cont fun t => ne_of_gt (hA_posDef t).det_pos
    have hlin_cont : Continuous (fun t : I → ℝ => ∑ i : I, w i * t i) :=
      BoxCovering.continuous_fsum _ _ fun i _ => continuous_const.mul (continuous_apply i)
    exact hlog_cont.sub hlin_cont
  -- Step 4 & 5: For every `ε > 0`, construct `t_ε` minimizing `F(t) + (ε/2) ∑ t_i^2`,
  -- and deduce `exp(t_ε i) * (u_iᵀ A(t_ε)⁻¹ u_i) = w_i - ε t_ε i` with `|ε t_ε i| ≤ √(2 ε F(0))`.
  have h_eps_sol : ∀ ε : ℝ, 0 < ε →
      ∃ t : I → ℝ,
        (∀ i : I, Real.exp (t i) * dotProduct (u i) ((A t)⁻¹ *ᵥ (u i)) = w i - ε * t i) ∧
        (∀ i : I, |ε * t i| ≤ Real.sqrt (2 * ε * F 0)) := by
    intro ε hε
    let G : (I → ℝ) → ℝ := fun t => F t + (ε / 2) * ∑ i : I, (t i) ^ 2
    have hG_cont : Continuous G :=
      hF_cont.add (continuous_const.mul (BoxCovering.continuous_fsum _ _ fun i _ => (continuous_apply i).pow 2))
    let R : ℝ := Real.sqrt (2 * (F 0 + 1) / ε)
    let K : Set (I → ℝ) := Metric.closedBall 0 R
    have hK_comp : IsCompact K := isCompact_closedBall 0 R
    have h0K : (0 : I → ℝ) ∈ K := by
      simp [K, Metric.mem_closedBall, R, Real.sqrt_nonneg]
    obtain ⟨t0, ht0K, ht0_minK⟩ := hK_comp.exists_isMinOn ⟨0, h0K⟩ hG_cont.continuousOn
    have hG0 : G 0 = F 0 := by simp [G]
    have ht0_global : ∀ t : I → ℝ, G t0 ≤ G t := by
      intro t
      by_cases htK : t ∈ K
      · exact ht0_minK htK
      · have hgt : R < ‖t‖ := by simpa [K, Metric.mem_closedBall, not_le] using htK
        have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
        have hF0_nonneg : 0 ≤ F 0 := hF_nonneg 0
        have hR2 : R ^ 2 = 2 * (F 0 + 1) / ε := Real.sq_sqrt (by positivity)
        have hnorm_le_sum : ‖t‖ ^ 2 ≤ ∑ i : I, (t i) ^ 2 := by
          by_cases hI : Nonempty I
          · obtain ⟨i_max, _, hi_max⟩ := Finset.exists_max_image Finset.univ (fun i : I => ‖t i‖)
              Finset.univ_nonempty
            have hnt : ‖t‖ ≤ ‖t i_max‖ := by
              rw [pi_norm_le_iff_of_nonneg (norm_nonneg _)]
              intro i
              exact hi_max i (Finset.mem_univ i)
            have hsq_le : ‖t‖ ^ 2 ≤ ‖t i_max‖ ^ 2 :=
              sq_le_sq' (by linarith [norm_nonneg t, norm_nonneg (t i_max)]) hnt
            rw [Real.norm_eq_abs, sq_abs] at hsq_le
            exact le_trans hsq_le (Finset.single_le_sum (fun i _ => sq_nonneg (t i)) (Finset.mem_univ i_max))
          · have : t = 0 := funext fun i => (hI ⟨i⟩).elim
            simp [this]
        have hsum_gt : 2 * (F 0 + 1) / ε < ∑ i : I, (t i) ^ 2 := by
          have : R ^ 2 < ‖t‖ ^ 2 := sq_lt_sq' (by linarith) hgt
          linarith
        have hGt : F 0 + 1 < G t := by
          have hFt := hF_nonneg t
          have hpen : F 0 + 1 < (ε / 2) * ∑ i : I, (t i) ^ 2 := by
            have := mul_lt_mul_of_pos_left hsum_gt (half_pos hε)
            have hsimp : (ε / 2) * (2 * (F 0 + 1) / ε) = F 0 + 1 := by field_simp
            linarith
          dsimp [G]; linarith
        have hGt0 : G t0 ≤ F 0 := by rw [← hG0]; exact ht0_minK h0K
        linarith
    -- Energy bound: `(ε/2) ∑ t0_i^2 ≤ F 0` ⇒ `|ε * t0 i| ≤ √(2 ε F 0)`
    have h_energy : ∀ i : I, |ε * t0 i| ≤ Real.sqrt (2 * ε * F 0) := by
      intro i
      have hGt0 : G t0 ≤ F 0 := by rw [← hG0]; exact ht0_global 0
      have hFt0 := hF_nonneg t0
      have hsq_sum : (ε / 2) * ∑ k : I, (t0 k) ^ 2 ≤ F 0 := by dsimp [G] at hGt0; linarith
      have hsingle : (t0 i) ^ 2 ≤ ∑ k : I, (t0 k) ^ 2 :=
        Finset.single_le_sum (fun k _ => sq_nonneg (t0 k)) (Finset.mem_univ i)
      have hsq : (ε * t0 i) ^ 2 ≤ 2 * ε * F 0 := by
        have h1 : (ε / 2) * (t0 i) ^ 2 ≤ F 0 :=
          le_trans (mul_le_mul_of_nonneg_left hsingle (le_of_lt (half_pos hε))) hsq_sum
        nlinarith
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt hsq
    -- First-order optimality along coordinate `i0` via Sylvester's rank-1 determinant lemma!
    have h_foc : ∀ i0 : I, Real.exp (t0 i0) * dotProduct (u i0) ((A t0)⁻¹ *ᵥ (u i0)) = w i0 - ε * t0 i0 := by
      intro i0
      let g : ℝ → ℝ := fun s => G (Function.update t0 i0 (t0 i0 + s))
      have hg_min : IsLocalMin g 0 := by
        refine Filter.Eventually.of_forall fun s => ?_
        have h0 : Function.update t0 i0 (t0 i0 + 0) = t0 := by simp
        dsimp [g]; rw [h0]; exact ht0_global _
      let c0 : ℝ := Real.exp (t0 i0) * dotProduct (u i0) ((A t0)⁻¹ *ᵥ (u i0))
      have hA_update : ∀ s : ℝ,
          (A (Function.update t0 i0 (t0 i0 + s))).det
            = (A t0).det * (1 + c0 * (Real.exp s - 1)) := by
        intro s
        have hM_eq : A (Function.update t0 i0 (t0 i0 + s))
            = A t0 + ((Real.exp s - 1) * Real.exp (t0 i0)) • Matrix.vecMulVec (u i0) (u i0) := by
          dsimp [A]
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
              ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
          have htail :
              ∑ i ∈ Finset.univ.erase i0,
                Real.exp (Function.update t0 i0 (t0 i0 + s) i) • Matrix.vecMulVec (u i) (u i)
              = ∑ i ∈ Finset.univ.erase i0, Real.exp (t0 i) • Matrix.vecMulVec (u i) (u i) := by
            refine Finset.sum_congr rfl fun i hi => ?_
            have hne : i ≠ i0 := Finset.ne_of_mem_erase hi
            simp [Function.update_of_ne hne]
          rw [htail, Function.update_self, Real.exp_add]
          ext a b
          simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
          ring
        have hdet_ne : (A t0).det ≠ 0 := ne_of_gt (hA_posDef t0).det_pos
        have hAinv : A t0 * (A t0)⁻¹ = 1 := Matrix.mul_nonsing_inv (A t0) (isUnit_iff_ne_zero.mpr hdet_ne)
        have hfact : A (Function.update t0 i0 (t0 i0 + s))
            = A t0 * (1 + Matrix.vecMulVec
                (((Real.exp s - 1) * Real.exp (t0 i0)) • ((A t0)⁻¹ *ᵥ (u i0))) (u i0)) := by
          rw [hM_eq, mul_add, mul_one]
          congr 1
          ext a b
          simp only [Matrix.mul_apply, Matrix.vecMulVec_apply, Matrix.smul_apply, Pi.smul_apply,
            smul_eq_mul, Matrix.mulVec, dotProduct]
          have h1 : ∑ k : Fin d, A t0 a k * (((Real.exp s - 1) * Real.exp (t0 i0)) *
              (∑ l : Fin d, (A t0)⁻¹ k l * u i0 l) * u i0 b)
              = ((Real.exp s - 1) * Real.exp (t0 i0)) *
                ((A t0 * (A t0)⁻¹) *ᵥ u i0) a * u i0 b := by
            simp only [Matrix.mul_apply, Matrix.mulVec, dotProduct, Finset.mul_sum, Finset.sum_mul]
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun l _ => ?_
            refine Finset.sum_congr rfl fun k _ => ?_
            ring
          rw [h1, hAinv, Matrix.one_mulVec]
          ring
        rw [hfact, Matrix.det_mul, BoxCovering.det_one_add_vecMulVec]
        congr 1
        simp only [c0, dotProduct_smul, smul_eq_mul]
        ring
      -- Explicit formula for `g s` near `s = 0`
      have hg_eq : ∀ s : ℝ,
          g s = Real.log (A t0).det + Real.log (1 + c0 * (Real.exp s - 1))
                - (∑ i : I, w i * t0 i) - w i0 * s
                + (ε / 2) * ((∑ i ∈ Finset.univ.erase i0, (t0 i) ^ 2) + (t0 i0 + s) ^ 2) := by
        intro s
        dsimp [g, G, F]
        have hdet_pos : 0 < (A t0).det := (hA_posDef t0).det_pos
        have hfac_pos : 0 < 1 + c0 * (Real.exp s - 1) := by
          have hprod_pos : 0 < (A (Function.update t0 i0 (t0 i0 + s))).det :=
            (hA_posDef _).det_pos
          rw [hA_update s] at hprod_pos
          exact (mul_pos_iff_of_pos_left hdet_pos).mp hprod_pos
        rw [hA_update s, Real.log_mul (ne_of_gt hdet_pos) (ne_of_gt hfac_pos)]
        have hsum1 : ∑ i : I, w i * Function.update t0 i0 (t0 i0 + s) i
            = (∑ i : I, w i * t0 i) + w i0 * s := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
              ← Finset.add_sum_erase Finset.univ (fun i => w i * t0 i) (Finset.mem_univ i0)]
          have htail : ∑ i ∈ Finset.univ.erase i0, w i * Function.update t0 i0 (t0 i0 + s) i
              = ∑ i ∈ Finset.univ.erase i0, w i * t0 i :=
            Finset.sum_congr rfl fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [htail, Function.update_self]; ring
        have hsum2 : ∑ i : I, (Function.update t0 i0 (t0 i0 + s) i) ^ 2
            = (∑ i ∈ Finset.univ.erase i0, (t0 i) ^ 2) + (t0 i0 + s) ^ 2 := by
          rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0), Function.update_self]
          have htail : ∑ i ∈ Finset.univ.erase i0, (Function.update t0 i0 (t0 i0 + s) i) ^ 2
              = ∑ i ∈ Finset.univ.erase i0, (t0 i) ^ 2 :=
            Finset.sum_congr rfl fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
          rw [htail]; ring
        rw [hsum1, hsum2]; ring
      have hderiv : HasDerivAt g (c0 - w i0 + ε * t0 i0) 0 := by
        have hfun : g = fun s =>
            Real.log (A t0).det + Real.log (1 + c0 * (Real.exp s - 1))
              - (∑ i : I, w i * t0 i) - w i0 * s
              + (ε / 2) * ((∑ i ∈ Finset.univ.erase i0, (t0 i) ^ 2) + (t0 i0 + s) ^ 2) :=
          funext hg_eq
        rw [hfun]
        have h1 : HasDerivAt (fun s => 1 + c0 * (Real.exp s - 1)) (c0 * Real.exp 0) 0 := by
          simpa using ((Real.hasDerivAt_exp 0).sub_const 1).const_mul c0 |>.const_add 1
        have h1' : HasDerivAt (fun s => 1 + c0 * (Real.exp s - 1)) c0 0 := by
          simpa using h1
        have hlog : HasDerivAt (fun s => Real.log (1 + c0 * (Real.exp s - 1))) (c0 / 1) 0 := by
          have hv : (1 + c0 * (Real.exp 0 - 1)) = 1 := by simp
          simpa [hv] using h1'.log (by rw [hv]; norm_num)
        have hlin : HasDerivAt (fun s => w i0 * s) (w i0) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).const_mul (w i0)
        have hquad : HasDerivAt (fun s => (t0 i0 + s) ^ 2) (2 * t0 i0) 0 := by
          have hq : HasDerivAt (fun s : ℝ => (t0 i0 + s) ^ 2) (((2 : ℕ) : ℝ) * (t0 i0 + 0) ^ (2 - 1) * 1) 0 :=
            ((hasDerivAt_id (0 : ℝ)).const_add (t0 i0)).pow 2
          convert hq using 1
          norm_num
        have hpen : HasDerivAt (fun s => (ε / 2) * ((∑ i ∈ Finset.univ.erase i0, (t0 i) ^ 2) + (t0 i0 + s) ^ 2))
            (ε * t0 i0) 0 := by
          have := (hquad.const_add (∑ i ∈ Finset.univ.erase i0, (t0 i) ^ 2)).const_mul (ε / 2)
          convert this using 1; ring
        have hcomb := (((hlog.const_add (Real.log (A t0).det)).sub_const (∑ i : I, w i * t0 i)).sub hlin).add hpen
        convert hcomb using 1; ring
      have hzero := hg_min.hasDerivAt_eq_zero hderiv
      linarith
    exact ⟨t0, h_foc, h_energy⟩
  -- Step 6 & 7: Fix `x ∈ ℝ^d`, shift to symmetric center `x'`, run sequence `ε_n = 1/(n+1) ↓ 0`,
  -- and extract a convergent subsequence with constant `m ∈ ℤ^d`.
  intro x
  let x' : Fin d → ℝ := x - ∑ j : Jpos, lam j.1 • ((1 / 2 : ℝ) • toReal (boxDiag (v j.1)))
  -- For each `n : ℕ`, let `ε_n = 1 / (n + 1)` and get `(m_n, θ_n)`
  have hseq : ∀ n : ℕ, ∃ (m : Fin d → ℤ) (θ : I → ℝ),
      (∀ i : I, |θ i| ≤ (w i + Real.sqrt (2 * (1 / ((n : ℝ) + 1)) * F 0)) / 2) ∧
      x' - toReal m = ∑ i : I, θ i • u i := by
    intro n
    set ε : ℝ := 1 / ((n : ℝ) + 1)
    have hε : 0 < ε := by positivity
    obtain ⟨t, hfoc, henergy⟩ := h_eps_sol ε hε
    have hAt : (A t).PosDef := hA_posDef t
    have hAt_inv : (A t)⁻¹.PosDef := hAt.inv
    obtain ⟨m, hm⟩ := BoxCovering.exists_closest_lattice_point hAt_inv x'
    set r : Fin d → ℝ := x' - toReal m
    let θ : I → ℝ := fun i => Real.exp (t i) * dotProduct (u i) ((A t)⁻¹ *ᵥ r)
    refine ⟨m, θ, ?_, ?_⟩
    · intro i
      have hbound := BoxCovering.closest_lattice_point_abs_le hAt_inv.isHermitian hm (v i.1.1 i.2)
      have htheta_abs : |θ i| ≤ (1 / 2 : ℝ) * (Real.exp (t i) * dotProduct (u i) ((A t)⁻¹ *ᵥ u i)) := by
        dsimp [θ]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos (t i)))
        linarith
      rw [hfoc i] at htheta_abs
      have hε_le := henergy i
      have hneg : -(ε * t i) ≤ Real.sqrt (2 * ε * F 0) := (abs_le.mp hε_le).1 |> fun h => by linarith
      linarith
    · -- `r = A(t) * (A(t)⁻¹ * r) = ∑_i θ_i u_i`
      have hdet_ne : (A t).det ≠ 0 := ne_of_gt hAt.det_pos
      have hAA : A t * (A t)⁻¹ = 1 := Matrix.mul_nonsing_inv (A t) (isUnit_iff_ne_zero.mpr hdet_ne)
      calc r = 1 *ᵥ r := (Matrix.one_mulVec r).symm
        _ = (A t * (A t)⁻¹) *ᵥ r := by rw [hAA]
        _ = A t *ᵥ ((A t)⁻¹ *ᵥ r) := by rw [Matrix.mulVec_mulVec]
        _ = ∑ i : I, θ i • u i := by
            ext k
            simp only [A, θ, Matrix.mulVec, dotProduct, Finset.sum_apply, Matrix.sum_apply,
              Matrix.smul_apply, Matrix.vecMulVec_apply, Pi.smul_apply, smul_eq_mul]
            calc ∑ l : Fin d, (∑ i : I, Real.exp (t i) * (u i k * u i l)) *
                    (∑ m : Fin d, (A t)⁻¹ l m * r m)
                = ∑ l : Fin d, ∑ i : I, Real.exp (t i) * (u i k * u i l) *
                    (∑ m : Fin d, (A t)⁻¹ l m * r m) := by
                      refine Finset.sum_congr rfl fun l _ => Finset.sum_mul _ _ _
              _ = ∑ i : I, ∑ l : Fin d, Real.exp (t i) * (u i k * u i l) *
                    (∑ m : Fin d, (A t)⁻¹ l m * r m) := Finset.sum_comm
              _ = ∑ i : I, Real.exp (t i) *
                    (∑ l : Fin d, u i l * ∑ m : Fin d, (A t)⁻¹ l m * r m) * u i k := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum, Finset.sum_mul]
                      refine Finset.sum_congr rfl fun l _ => by ring
  choose m_seq θ_seq hθ_bound h_repr using hseq
  -- Uniform bound on `θ_seq n` ⇒ lies in a compact box `Kθ`
  let Bθ : I → ℝ := fun i => (w i + Real.sqrt (2 * 1 * F 0)) / 2
  let Kθ : Set (I → ℝ) := Set.pi Set.univ fun i => Set.Icc (-Bθ i) (Bθ i)
  have hKθ_comp : IsCompact Kθ := isCompact_univ_pi fun i => isCompact_Icc
  have hθ_mem : ∀ n : ℕ, θ_seq n ∈ Kθ := by
    intro n i _
    have h1 := hθ_bound n i
    have h2 : Real.sqrt (2 * (1 / ((n : ℝ) + 1)) * F 0) ≤ Real.sqrt (2 * 1 * F 0) := by
      apply Real.sqrt_le_sqrt
      have hF0 := hF_nonneg 0
      have hle : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      nlinarith
    have h3 : |θ_seq n i| ≤ Bθ i := by dsimp [Bθ]; linarith
    exact abs_le.mp h3
  -- Extract convergent subsequence `θ_seq ∘ φ → θ_lim`
  obtain ⟨θ_lim, _, φ, hφ_mono, hθ_tendsto⟩ := hKθ_comp.tendsto_subseq hθ_mem
  -- Along `φ`, `toReal (m_seq (φ n)) = x' - ∑ i, θ_seq (φ n) i • u i` converges, hence is bounded,
  -- hence takes values in a finite lattice set; pass to a constant-`m` subsequence!
  have hm_tendsto : Filter.Tendsto (fun n => toReal (m_seq (φ n))) Filter.atTop
      (nhds (x' - ∑ i : I, θ_lim i • u i)) := by
    have hsum_tend : Filter.Tendsto (fun n => ∑ i : I, θ_seq (φ n) i • u i) Filter.atTop
        (nhds (∑ i : I, θ_lim i • u i)) :=
      BoxCovering.tendsto_fsum _ _ _ fun i _ =>
        ((continuous_apply i).tendsto θ_lim |>.comp hθ_tendsto).smul_const (u i)
    have hsub : Filter.Tendsto (fun n => x' - ∑ i : I, θ_seq (φ n) i • u i) Filter.atTop
        (nhds (x' - ∑ i : I, θ_lim i • u i)) :=
      tendsto_const_nhds.sub hsum_tend
    refine hsub.congr fun n => ?_
    ext k
    have hk := congrFun (h_repr (φ n)) k
    simp only [Pi.sub_apply] at hk ⊢
    linarith
  -- Since `toReal (m_seq (φ n))` converges in `ℝ^d` and `toReal '' ℤ^d` is discrete (`‖toReal a - toReal b‖ ≥ 1` for `a ≠ b`),
  -- `m_seq (φ n)` is eventually constant!
  have hm_cauchy : CauchySeq (fun n => toReal (m_seq (φ n))) := hm_tendsto.cauchySeq
  rw [Metric.cauchySeq_iff] at hm_cauchy
  obtain ⟨N0, hN0⟩ := hm_cauchy (1 / 2) (by norm_num)
  have hm_const : ∀ n ≥ N0, m_seq (φ n) = m_seq (φ N0) := by
    intro n hn
    by_contra hne
    have hdist : (1 : ℝ) ≤ dist (toReal (m_seq (φ n))) (toReal (m_seq (φ N0))) := by
      have hex : ∃ k : Fin d, m_seq (φ n) k ≠ m_seq (φ N0) k := by
        by_contra hall; push_neg at hall; exact hne (funext hall)
      obtain ⟨k, hk⟩ := hex
      have h1 : (1 : ℤ) ≤ |m_seq (φ n) k - m_seq (φ N0) k| :=
        Int.one_le_abs (sub_ne_zero.mpr hk)
      have h1r : (1 : ℝ) ≤ |(m_seq (φ n) k : ℝ) - (m_seq (φ N0) k : ℝ)| := by exact_mod_cast h1
      have hle : dist (toReal (m_seq (φ n)) k) (toReal (m_seq (φ N0)) k)
          ≤ dist (toReal (m_seq (φ n))) (toReal (m_seq (φ N0))) :=
        dist_le_pi_dist _ _ k
      simpa [toReal, Real.dist_eq] using le_trans h1r hle
    have hlt := hN0 n hn N0 le_rfl
    linarith
  let m_lim : Fin d → ℤ := m_seq (φ N0)
  have h_lim_eq : x' - toReal m_lim = ∑ i : I, θ_lim i • u i := by
    have hev : ∀ᶠ n in Filter.atTop, toReal (m_seq (φ n)) = toReal m_lim :=
      Filter.eventually_atTop.mpr ⟨N0, fun n hn => by rw [hm_const n hn]⟩
    have hconst_tend : Filter.Tendsto (fun n => toReal (m_seq (φ n))) Filter.atTop (nhds (toReal m_lim)) :=
      tendsto_const_nhds.congr' (hev.mono fun n hn => hn.symm)
    have huniq := tendsto_nhds_unique hm_tendsto hconst_tend
    ext k
    have hk := congrFun huniq k
    simp only [Pi.sub_apply] at hk ⊢
    linarith
  have hθ_lim_bound : ∀ i : I, |θ_lim i| ≤ w i / 2 := by
    intro i
    have h1 : Filter.Tendsto (fun n => |θ_seq (φ n) i|) Filter.atTop (nhds |θ_lim i|) :=
      ((continuous_abs.comp (continuous_apply i)).tendsto θ_lim).comp hθ_tendsto
    have h2 : Filter.Tendsto (fun n => (w i + Real.sqrt (2 * (1 / ((φ n : ℝ) + 1)) * F 0)) / 2)
        Filter.atTop (nhds (w i / 2)) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      have hsq : Filter.Tendsto (fun n => Real.sqrt (2 * (1 / ((φ n : ℝ) + 1)) * F 0))
          Filter.atTop (nhds 0) := by
        have := ((hinv.const_mul 2).mul_const (F 0)).sqrt
        simpa using this
      have := (hsq.const_add (w i)).div_const 2
      simpa using this
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hθ_bound (φ n) i)
  -- Translate back from `Z` to `∑_j λ_j B_j`!
  let b : J → Fin d → ℝ := fun j =>
    if hj : 0 < lam j then
      ∑ k : Fin d, (θ_lim (⟨j, hj⟩, k) / lam j + 1 / 2) • toReal (v j k)
    else 0
  refine ⟨m_lim, b, ?_, ?_⟩
  · intro j
    by_cases hj : 0 < lam j
    · simp only [b, dif_pos hj]
      refine ⟨fun k => θ_lim (⟨j, hj⟩, k) / lam j + 1 / 2, fun k => ?_, rfl⟩
      have hb := abs_le.mp (hθ_lim_bound (⟨j, hj⟩, k))
      have hle : -(1 / 2 : ℝ) ≤ θ_lim (⟨j, hj⟩, k) / lam j ∧ θ_lim (⟨j, hj⟩, k) / lam j ≤ 1 / 2 := by
        constructor
        · rw [le_div_iff₀ hj]; dsimp [w] at hb; linarith
        · rw [div_le_iff₀ hj]; dsimp [w] at hb; linarith
      exact ⟨by linarith, by linarith⟩
    · simp only [b, dif_neg hj]
      exact ⟨fun _ => 0, fun _ => ⟨le_rfl, zero_le_one⟩, by simp⟩
  · -- Verify `(∑ j, lam j • b j) + toReal m_lim = x`
    have hsum_b : ∑ j : J, lam j • b j
        = (∑ i : I, θ_lim i • u i)
          + ∑ j : Jpos, lam j.1 • ((1 / 2 : ℝ) • toReal (boxDiag (v j.1))) := by
      have hfilt : ∑ j : J, lam j • b j = ∑ j : Jpos, lam j.1 • b j.1 := by
        have h1 : (∑ j : Jpos, lam j.1 • b j.1)
            = ∑ j ∈ Finset.univ.filter (fun j : J => 0 < lam j), lam j • b j :=
          (Finset.sum_subtype (Finset.univ.filter (fun j : J => 0 < lam j))
            (by intro j; simp) (fun j => lam j • b j)).symm
        rw [h1]
        refine (Finset.sum_subset (Finset.filter_subset _ _) fun j _ hnot => ?_).symm
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_lt] at hnot
        have : lam j = 0 := le_antisymm hnot (hlam_nonneg j)
        simp [this]
      rw [hfilt, Fintype.sum_prod_type, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [b, dite_eq_left j.2, Finset.smul_sum, boxDiag]
      have hdiag : toReal (∑ k : Fin d, v j.1 k) = ∑ k : Fin d, toReal (v j.1 k) := by
        ext l; simp [toReal, Finset.sum_apply]
      rw [hdiag, Finset.smul_sum, Finset.smul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [smul_smul, smul_smul, ← add_smul]
      congr 1
      have hne : lam j.1 ≠ 0 := ne_of_gt j.2
      have hsub_eq : (⟨j.1, j.2⟩ : Jpos) = j := Subtype.eta j j.2
      rw [hsub_eq]
      field_simp [hne]
    rw [hsum_b]
    dsimp [x'] at h_lim_eq
    ext k
    have hk := congrFun h_lim_eq k
    simp only [Pi.sub_apply, Pi.add_apply] at hk ⊢
    linarith

end OdaSelf
