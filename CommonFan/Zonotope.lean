import CommonFan.Perturbation

noncomputable section
open scoped Matrix
namespace CommonFan

/-- Theorem 2. The symmetric zonotope covers modulo the lattice in any dimension.
    The coefficient formulation also permits zero weights. -/
theorem weighted_zonotope_covers {d : ℕ} {I : Type*} [Fintype I]
    (v : I → Fin d → ℤ) (w : I → ℝ) (hw : ∀ i, 0 ≤ w i)
    (hr : RankCondition (fun i => toReal (v i)) w) (x' : Fin d → ℝ) :
    ∃ (m : Fin d → ℤ) (a : I → ℝ), (∀ i, |a i| ≤ w i / 2) ∧
      x' - toReal m = ∑ i, a i • toReal (v i) := by
  classical
  let u := fun i => toReal (v i)
  let A : (I → ℝ) → Matrix (Fin d) (Fin d) ℝ :=
    fun t => ∑ i : I, Real.exp (t i) • Matrix.vecMulVec (u i) (u i)
  let δ (n : ℕ) := 1 / ((n : ℝ)+1)
  have hseq : ∀ n : ℕ, ∃ (m : Fin d → ℤ) (θ : I → ℝ),
      (∀ i : I, |θ i| ≤ ((w i + δ n)*(1+δ n)) / 2) ∧
      x' - toReal m = ∑ i : I, θ i • u i := by
    intro n
    obtain ⟨t,hAt',hfoc⟩ := Zonotope.approximate v w hw hr (δ n) (by unfold δ; positivity)
    have hAt : (A t).PosDef := hAt'
    have hAt_inv : (A t)⁻¹.PosDef := hAt.inv
    obtain ⟨m, hm⟩ := BoxCovering.exists_closest_lattice_point hAt_inv x'
    set r : Fin d → ℝ := x' - toReal m
    let θ : I → ℝ := fun i => Real.exp (t i) * dotProduct (u i) ((A t)⁻¹ *ᵥ r)
    refine ⟨m, θ, ?_, ?_⟩
    · intro i
      have hbound := BoxCovering.closest_lattice_point_abs_le hAt_inv.isHermitian hm (v i)
      have htheta_abs : |θ i| ≤ (1 / 2 : ℝ) * (Real.exp (t i) * dotProduct (u i) ((A t)⁻¹ *ᵥ u i)) := by
        dsimp [θ]
        rw [abs_mul, abs_of_pos (Real.exp_pos _)]
        have := mul_le_mul_of_nonneg_left hbound (le_of_lt (Real.exp_pos (t i)))
        linarith
      have hh : Real.exp (t i) * dotProduct (u i) ((A t)⁻¹ *ᵥ u i) ≤
          (w i + δ n)*(1+δ n) := hfoc i
      linarith only [htheta_abs,hh]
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
  let Bθ : I → ℝ := fun i => w i + 1
  let Kθ : Set (I → ℝ) := Set.pi Set.univ fun i => Set.Icc (-Bθ i) (Bθ i)
  have hKθ_comp : IsCompact Kθ := isCompact_univ_pi fun i => isCompact_Icc
  have hθ_mem : ∀ n : ℕ, θ_seq n ∈ Kθ := by
    intro n i _
    have he : δ n ≤ 1 := by
      dsimp [δ]; rw [div_le_one (by positivity)]; linarith
    have h0 : 0 ≤ δ n := by unfold δ; positivity
    have h2 : (w i + δ n)*(1+δ n) ≤ (w i + 1)*2 :=
      mul_le_mul (by linarith) (by linarith) (by linarith) (by linarith [hw i])
    apply abs_le.mp
    unfold Bθ
    linarith [hθ_bound n i]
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
        by_contra hall; push Not at hall; exact hne (funext hall)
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
    have h2 : Filter.Tendsto (fun n => ((w i + δ (φ n))*(1+δ (φ n))) / 2)
        Filter.atTop (nhds (w i / 2)) := by
      have hinv : Filter.Tendsto (fun n : ℕ => (1 : ℝ) / ((φ n : ℝ) + 1)) Filter.atTop (nhds 0) := by
        have hnat : Filter.Tendsto (fun n : ℕ => ((φ n : ℝ) + 1)) Filter.atTop Filter.atTop :=
          (tendsto_natCast_atTop_atTop.comp hφ_mono.tendsto_atTop).atTop_add tendsto_const_nhds
        exact tendsto_const_nhds.div_atTop hnat
      have hδ : Filter.Tendsto (fun n => δ (φ n)) Filter.atTop (nhds 0) := hinv
      simpa using (((hδ.const_add (w i)).mul (hδ.const_add 1)).div_const 2)
    exact le_of_tendsto_of_tendsto h1 h2 (Filter.Eventually.of_forall fun n => hθ_bound (φ n) i)
  exact ⟨m_lim,θ_lim,hθ_lim_bound,h_lim_eq⟩

end CommonFan
