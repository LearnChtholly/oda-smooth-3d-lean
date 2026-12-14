import CommonFan.Defs
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Data.Real.StarOrdered
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Group.Matrix
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Topology.Sequences

noncomputable section

open scoped BigOperators Matrix

namespace CommonFan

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
      push Not at hlt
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

end CommonFan
