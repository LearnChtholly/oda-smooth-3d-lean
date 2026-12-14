import CommonFan.Determinant
noncomputable section
open scoped Matrix
namespace CommonFan.Zonotope

/-- Write the paper's variables as sᵢ = exp(tᵢ), tᵢ ≤ 0. A perturbation of
    sᵢ by the factor 1/(1+δ) gives a uniform bound without differentiating. -/
lemma approximate {d : ℕ} {I : Type*} [Fintype I]
    (v : I → Fin d → ℤ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : RankCondition (fun i => toReal (v i)) w) (δ : ℝ) (hδ : 0 < δ) :
    ∃ t : I → ℝ, (gram v t).PosDef ∧
      ∀ i, Real.exp (t i) * dotProduct (toReal (v i)) ((gram v t)⁻¹ *ᵥ toReal (v i)) ≤
        (w i + δ)*(1+δ) := by
  classical
  let u := fun i => toReal (v i)
  let A : (I → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun t => ∑ i : I, Real.exp (t i) • Matrix.vecMulVec (u i) (u i)
  let F : (I → ℝ) → ℝ := fun t => Real.log (A t).det - ∑ i : I, w i * t i
  have hA_posDef (t : I → ℝ) : (A t).PosDef := by
    obtain ⟨f,hf,_⟩ := hr.greedy hw 0 (fun _ => le_rfl)
    exact (block v t f hf).1
  let T : Set (I → ℝ) := {t | ∀ i, t i ≤ 0}
  have nonempty : (F '' T).Nonempty := ⟨F 0,0,fun _ => le_rfl,rfl⟩
  have lower : BddBelow (F '' T) := by
    refine ⟨0,?_⟩
    rintro _ ⟨t,ht,rfl⟩
    obtain ⟨f,hf,hs⟩ := hr.greedy hw t ht
    exact sub_nonneg.mpr (hs.trans (block v t f hf).2)
  obtain ⟨_,⟨t0,ht0,rfl⟩,hnear⟩ := exists_lt_of_csInf_lt nonempty
    (show sInf (F '' T) < sInf (F '' T) + δ^2 by linarith [sq_pos_of_pos hδ])
  refine ⟨t0,hA_posDef t0,?_⟩
  intro i0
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
  let s := -Real.log (1+δ)
  let t := Function.update t0 i0 (t0 i0 + s)
  have hδ1 : 0 < 1+δ := by linarith
  have ht : t ∈ T := by
    intro i
    by_cases hi : i = i0
    · subst i
      simp only [t,Function.update_self,s]
      linarith [ht0 i0,Real.log_nonneg (show 1 ≤ 1+δ by linarith)]
    · simpa [t,Function.update_of_ne hi] using ht0 i
  have hcmp : F t0 < F t + δ^2 :=
    hnear.trans_le (add_le_add_left (csInf_le lower (Set.mem_image_of_mem F ht)) _)
  have hdet_pos := (hA_posDef t0).det_pos
  have hfac : 0 < 1 + c0 * (Real.exp s - 1) := by
    have hp := (hA_posDef t).det_pos
    rw [show (A t).det = _ from hA_update s] at hp
    exact (mul_pos_iff_of_pos_left hdet_pos).mp hp
  have hsum1 : ∑ i : I, w i * Function.update t0 i0 (t0 i0 + s) i
      = (∑ i : I, w i * t0 i) + w i0 * s := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i0),
        ← Finset.add_sum_erase Finset.univ (fun i => w i * t0 i) (Finset.mem_univ i0)]
    have htail : ∑ i ∈ Finset.univ.erase i0, w i * Function.update t0 i0 (t0 i0 + s) i
        = ∑ i ∈ Finset.univ.erase i0, w i * t0 i :=
      Finset.sum_congr rfl fun i hi => by simp [Function.update_of_ne (Finset.ne_of_mem_erase hi)]
    rw [htail, Function.update_self]; ring
  have hlog : -δ^2 < Real.log (1 + c0 * (Real.exp s - 1)) - w i0 * s := by
    dsimp only [F,t] at hcmp
    rw [hA_update,Real.log_mul hdet_pos.ne' hfac.ne',hsum1] at hcmp
    linarith only [hcmp]
  have he : Real.exp s - 1 = -δ / (1 + δ) := by
    dsimp [s]
    rw [Real.exp_neg,Real.exp_log hδ1]
    field_simp; ring
  have hle := Real.log_le_sub_one_of_pos hfac
  rw [he] at hle hlog
  have hlin := mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hδ1) (hw i0)
  dsimp only [s] at hlog
  have hh : c0 * δ / (1+δ) ≤ (w i0 + δ)*δ := by
    rw [mul_div_assoc]
    rw [neg_div,mul_neg] at hle hlog
    linarith only [hle,hlog,hlin]
  change c0 ≤ _
  apply le_of_mul_le_mul_right _ hδ
  linarith only [(div_le_iff₀ hδ1).mp hh]

end CommonFan.Zonotope
