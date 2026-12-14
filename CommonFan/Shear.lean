import CommonFan.Corners

noncomputable section
open scoped BigOperators Matrix
namespace CommonFan

def Reaches {F : SmoothFan} (L : SmoothPolytope F) (r : F.RayIdx) : Prop :=
  ∃ ρ : F.ConeIdx, 2 ≤ L.h r - intPairing (F.ray r) (L.vertex ρ)

/-- Given a base corner cone `ρ` with rays `{r_base, r_left, r_right}`:
    - If `L` reaches height `≥ 2` (and if `require_right = true`, reaches height `≥ 2` on the
      side facet `r_right`), AND `L` contains the height-1 points obtained by increasing
      `r_left`-slack or `r_right`-slack by `1` at height `1` (the height-1 triangle),
    - Then `L` contains a lattice point `q` at height `2` whose `(r_left, r_right)`-slacks are
      `(0, 0)`, `(1, 0)`, or `(0, 1)` (and specifically `(0, 0)` or `(1, 0)` when `require_right`). -/
private lemma height_two_witness_at_corner {F : SmoothFan} (L : SmoothPolytope F)
    (ρ : F.ConeIdx) (j_base j_left j_right : Fin 3)
    (hbl : j_base ≠ j_left) (hbr : j_base ≠ j_right) (hlr : j_left ≠ j_right)
    (h_height1_left :
      toReal (L.vertex ρ + F.edgeStep ρ j_base + F.edgeStep ρ j_left) ∈ L.toSet)
    (h_height1_right :
      toReal (L.vertex ρ + F.edgeStep ρ j_base + F.edgeStep ρ j_right) ∈ L.toSet)
    (h_reach2 : ∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
      2 ≤ L.h (F.coneRays ρ j_base) - intPairing (F.ray (F.coneRays ρ j_base)) w) :
    ∃ q : Fin 3 → ℤ, toReal q ∈ L.toSet ∧
      L.h (F.coneRays ρ j_base) - intPairing (F.ray (F.coneRays ρ j_base)) q = 2 ∧
      ((L.h (F.coneRays ρ j_left) - intPairing (F.ray (F.coneRays ρ j_left)) q = 0 ∧
        L.h (F.coneRays ρ j_right) - intPairing (F.ray (F.coneRays ρ j_right)) q = 0) ∨
       (L.h (F.coneRays ρ j_left) - intPairing (F.ray (F.coneRays ρ j_left)) q = 1 ∧
        L.h (F.coneRays ρ j_right) - intPairing (F.ray (F.coneRays ρ j_right)) q = 0) ∨
       (L.h (F.coneRays ρ j_left) - intPairing (F.ray (F.coneRays ρ j_left)) q = 0 ∧
        L.h (F.coneRays ρ j_right) - intPairing (F.ray (F.coneRays ρ j_right)) q = 1)) := by
  let r_base := F.coneRays ρ j_base
  let r_left := F.coneRays ρ j_left
  let r_right := F.coneRays ρ j_right
  let e_up := F.edgeStep ρ j_base
  by_cases hlen : 2 ≤ L.edgeLength ρ j_base
  · -- Leaving edge has length `ℓ ≥ 2`: `q = vertex ρ + 2 • e_up ∈ L`!
    let q := L.vertex ρ + (2 : ℤ) • e_up
    have hq_mem : toReal q ∈ L.toSet := by
      have hℓ_r : (2 : ℝ) ≤ (L.edgeLength ρ j_base : ℝ) := by exact_mod_cast hlen
      have hℓ_pos : (0 : ℝ) < (L.edgeLength ρ j_base : ℝ) := by linarith
      have hcomb : toReal q
          = (1 - 2 / (L.edgeLength ρ j_base : ℝ)) • toReal (L.vertex ρ)
            + (2 / (L.edgeLength ρ j_base : ℝ)) • toReal (L.vertex (F.adj ρ j_base)) := by
        rw [L.vertex_adj_eq ρ j_base]
        ext idx
        simp only [q, e_up, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        have hne : (L.edgeLength ρ j_base : ℝ) ≠ 0 := ne_of_gt hℓ_pos
        field_simp [hne]
        ring
      rw [hcomb]
      refine L.convex_toSet (L.vertex_mem ρ) (L.vertex_mem (F.adj ρ j_base)) ?_ ?_ (by ring)
      · have : 2 / (L.edgeLength ρ j_base : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr hℓ_r
        linarith
      · exact div_nonneg (by norm_num) (le_of_lt hℓ_pos)
    refine ⟨q, hq_mem, ?_, Or.inl ⟨?_, ?_⟩⟩
    · dsimp only [q, e_up]
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight ρ j_base,
          F.intPairing_coneRay_edgeStep ρ j_base j_base]
      simp
    · dsimp only [q, e_up]
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight ρ j_left,
          F.intPairing_coneRay_edgeStep ρ j_left j_base]
      simp [hbl.symm]
    · dsimp only [q, e_up]
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight ρ j_right,
          F.intPairing_coneRay_edgeStep ρ j_right j_base]
      simp [hbr.symm]
  · -- Leaving edge has length `1`: inspect adjacent cone `ν = adj ρ j_base` at height `1`!
    have hℓ1 : L.edgeLength ρ j_base = 1 := by
      have := L.edgeLength_pos ρ j_base; omega
    let ν := F.adj ρ j_base
    obtain ⟨m_cap, m_left, m_right, hcl, hcr, hlr', hm_left, hm_right, _, _,
      hf_eq, _, _⟩ := adj_cone_data F ρ hbl hbr hlr
    let v := L.vertex ν
    have hv_eq : v = L.vertex ρ + e_up := by
      dsimp [v, ν, e_up]; rw [L.vertex_adj_eq ρ j_base, hℓ1, one_smul]
    let f := F.edgeStep ν m_cap
    let g_left := F.edgeStep ν m_left
    let g_right := F.edgeStep ν m_right
    have hf_ht : -intPairing (F.ray r_base) f = -1 := by
      dsimp only [f, ν, r_base]
      rw [hf_eq, intPairing_neg_right, F.intPairing_coneRay_edgeStep ρ j_base j_base]
      simp
    have hpair_left_gl : intPairing (F.ray r_left) g_left = -1 := by
      dsimp only [r_left, g_left, ν]; rw [← hm_left, F.intPairing_coneRay_edgeStep]; simp
    have hpair_left_gr : intPairing (F.ray r_left) g_right = 0 := by
      dsimp only [r_left, g_right, ν]; rw [← hm_left, F.intPairing_coneRay_edgeStep]; simp [hlr']
    have hpair_left_f : intPairing (F.ray r_left) f = 0 := by
      dsimp only [r_left, f, ν]; rw [← hm_left, F.intPairing_coneRay_edgeStep]; simp [hcl.symm]
    have hpair_right_gl : intPairing (F.ray r_right) g_left = 0 := by
      dsimp only [r_right, g_left, ν]; rw [← hm_right, F.intPairing_coneRay_edgeStep]; simp [hlr'.symm]
    have hpair_right_gr : intPairing (F.ray r_right) g_right = -1 := by
      dsimp only [r_right, g_right, ν]; rw [← hm_right, F.intPairing_coneRay_edgeStep]; simp
    have hpair_right_f : intPairing (F.ray r_right) f = 0 := by
      dsimp only [r_right, f, ν]; rw [← hm_right, F.intPairing_coneRay_edgeStep]; simp [hcr.symm]
    have hpair_base_eup : intPairing (F.ray r_base) e_up = -1 := by
      dsimp only [r_base, e_up]; rw [F.intPairing_coneRay_edgeStep]; simp
    have hpair_left_eup : intPairing (F.ray r_left) e_up = 0 := by
      dsimp only [r_left, e_up]; rw [F.intPairing_coneRay_edgeStep]; simp [hbl.symm]
    have hpair_right_eup : intPairing (F.ray r_right) e_up = 0 := by
      dsimp only [r_right, e_up]; rw [F.intPairing_coneRay_edgeStep]; simp [hbr.symm]
    let c_left : ℤ := -intPairing (F.ray r_base) g_left
    let c_right : ℤ := -intPairing (F.ray r_base) g_right
    -- Using `w ∈ L` at height `≥ 2`, show `c_left ≥ 1 ∨ c_right ≥ 1`!
    have hc_some : 1 ≤ c_left ∨ 1 ≤ c_right := by
      obtain ⟨w, hw_mem, hw_ht⟩ := h_reach2
      have hexp := F.expand_in_edgeBasis ν (w - v)
      let α : Fin 3 → ℤ := fun m => -intPairing (F.ray (F.coneRays ν m)) (w - v)
      have hα_nonneg : ∀ m, 0 ≤ α m := fun m => by
        dsimp [α]
        rw [intPairing_sub_right, L.vertex_tight ν m]
        have hle := hw_mem (F.coneRays ν m)
        rw [pairing_toReal] at hle
        have hz : intPairing (F.ray (F.coneRays ν m)) w ≤ L.h (F.coneRays ν m) := by exact_mod_cast hle
        omega
      have hsum_eq : w - v = α m_cap • f + α m_left • g_left + α m_right • g_right := by
        have hperm : ∀ G : Fin 3 → (Fin 3 → ℤ),
            ∑ m : Fin 3, G m = G m_cap + G m_left + G m_right := by
          intro G
          have hfin : (Finset.univ : Finset (Fin 3)) = {m_cap, m_left, m_right} := by
            ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            exact fin3_exhaust hcl hcr hlr' x
          rw [hfin, Finset.sum_insert (by simp [hcl, hcr]), Finset.sum_insert (by simp [hlr']),
              Finset.sum_singleton, add_assoc]
        simpa [α, f, g_left, g_right, add_assoc] using hexp.trans (hperm _)
      have hht_diff : 1 ≤ -intPairing (F.ray r_base) (w - v) := by
        rw [intPairing_sub_right, hv_eq, intPairing_add_right, hpair_base_eup]
        have ht : intPairing (F.ray r_base) (L.vertex ρ) = L.h r_base := L.vertex_tight ρ j_base
        dsimp only [r_base] at ht ⊢
        omega
      rw [hsum_eq, intPairing_add_right, intPairing_add_right,
          intPairing_smul_right, intPairing_smul_right, intPairing_smul_right] at hht_diff
      have hcalc : -intPairing (F.ray r_base) f * α m_cap +
          c_left * α m_left + c_right * α m_right ≥ 1 := by
        dsimp [c_left, c_right]; linarith
      rw [hf_ht] at hcalc
      have h0 := hα_nonneg m_cap
      have h1 := hα_nonneg m_left
      have h2 := hα_nonneg m_right
      by_contra hnot; push Not at hnot
      nlinarith
    -- Construct witness `q = v + g + (c - 1) • f` from whichever `g ∈ {g_left, g_right}` has `c ≥ 1`!
    rcases hc_some with hcl_pos | hcr_pos
    · -- `g = g_left`, `c = c_left ≥ 1`
      let p1 := v + g_left
      let p2 := v + g_left + c_left • f
      let q := v + g_left + (c_left - 1) • f
      have hp1_mem : toReal p1 ∈ L.toSet := L.first_step_mem ν m_left
      -- Check `p2 = L.vertex ρ + e_up + e_left` (it has exact same pairings with the 3 rays of `ρ`!)
      have hp2_eq : p2 = L.vertex ρ + e_up + F.edgeStep ρ j_left := by
        have hdiff := F.expand_in_edgeBasis ρ (p2 - L.vertex ρ)
        have hsub_p2 : p2 - L.vertex ρ = e_up + g_left + c_left • f := by
          dsimp only [p2]; rw [hv_eq]; abel
        have hpair_base : intPairing (F.ray r_base) (p2 - L.vertex ρ) = -1 := by
          rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right, hpair_base_eup]
          have h2 : intPairing (F.ray r_base) g_left = -c_left := by dsimp [c_left]; ring
          have h3 : intPairing (F.ray r_base) f = 1 := by linarith [hf_ht]
          rw [h2, h3]; ring
        have hpair_left : intPairing (F.ray r_left) (p2 - L.vertex ρ) = -1 := by
          rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
              hpair_left_eup, hpair_left_gl, hpair_left_f]
          ring
        have hpair_right : intPairing (F.ray r_right) (p2 - L.vertex ρ) = 0 := by
          rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
              hpair_right_eup, hpair_right_gl, hpair_right_f]
          ring
        have hfin : (Finset.univ : Finset (Fin 3)) = {j_base, j_left, j_right} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hbl hbr hlr x
        rw [hfin, Finset.sum_insert (by simp [hbl, hbr]), Finset.sum_insert (by simp [hlr]),
            Finset.sum_singleton] at hdiff
        change p2 - L.vertex ρ = (-intPairing (F.ray r_base) (p2 - L.vertex ρ)) • e_up +
            ((-intPairing (F.ray r_left) (p2 - L.vertex ρ)) • F.edgeStep ρ j_left +
             (-intPairing (F.ray r_right) (p2 - L.vertex ρ)) • F.edgeStep ρ j_right) at hdiff
        rw [hpair_base, hpair_left, hpair_right] at hdiff
        ext idx
        have := congrFun hdiff idx
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg, neg_zero,
          one_mul, zero_mul, add_zero] at this ⊢
        linarith
      have hp2_mem : toReal p2 ∈ L.toSet := by rw [hp2_eq]; exact h_height1_left
      have hq_mem : toReal q ∈ L.toSet := by
        have hc_r : (1 : ℝ) ≤ (c_left : ℝ) := by exact_mod_cast hcl_pos
        have hc_pos_r : (0 : ℝ) < (c_left : ℝ) := by linarith
        have hcomb : toReal q = (c_left : ℝ)⁻¹ • toReal p1 + (1 - (c_left : ℝ)⁻¹) • toReal p2 := by
          ext idx
          simp only [q, p1, p2, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one]
          have hne : (c_left : ℝ) ≠ 0 := ne_of_gt hc_pos_r
          field_simp [hne]
          ring
        rw [hcomb]
        exact L.convex_toSet hp1_mem hp2_mem (inv_nonneg.mpr (le_of_lt hc_pos_r))
          (by have := inv_le_one_of_one_le₀ hc_r; linarith) (by ring)
      refine ⟨q, hq_mem, ?_, Or.inr (Or.inl ⟨?_, ?_⟩)⟩
      · change L.h r_base - intPairing (F.ray r_base) q = 2
        dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, L.vertex_tight ρ j_base, hpair_base_eup]
        have h2 : intPairing (F.ray r_base) g_left = -c_left := by dsimp [c_left]; ring
        have h3 : intPairing (F.ray r_base) f = 1 := by linarith [hf_ht]
        rw [h2, h3]; ring
      · change L.h r_left - intPairing (F.ray r_left) q = 1
        dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, L.vertex_tight ρ j_left, hpair_left_eup, hpair_left_gl, hpair_left_f]
        ring
      · change L.h r_right - intPairing (F.ray r_right) q = 0
        dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, L.vertex_tight ρ j_right, hpair_right_eup, hpair_right_gl, hpair_right_f]
        ring
    · -- `g = g_right`, `c = c_right ≥ 1`
      let p1 := v + g_right
      let p2 := v + g_right + c_right • f
      let q := v + g_right + (c_right - 1) • f
      have hp1_mem : toReal p1 ∈ L.toSet := L.first_step_mem ν m_right
      have hp2_eq : p2 = L.vertex ρ + e_up + F.edgeStep ρ j_right := by
        have hdiff := F.expand_in_edgeBasis ρ (p2 - L.vertex ρ)
        have hsub_p2 : p2 - L.vertex ρ = e_up + g_right + c_right • f := by
          dsimp only [p2]; rw [hv_eq]; abel
        have hpair_base : intPairing (F.ray r_base) (p2 - L.vertex ρ) = -1 := by
          rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right, hpair_base_eup]
          have h2 : intPairing (F.ray r_base) g_right = -c_right := by dsimp [c_right]; ring
          have h3 : intPairing (F.ray r_base) f = 1 := by linarith [hf_ht]
          rw [h2, h3]; ring
        have hpair_left : intPairing (F.ray r_left) (p2 - L.vertex ρ) = 0 := by
          rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
              hpair_left_eup, hpair_left_gr, hpair_left_f]
          ring
        have hpair_right : intPairing (F.ray r_right) (p2 - L.vertex ρ) = -1 := by
          rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
              hpair_right_eup, hpair_right_gr, hpair_right_f]
          ring
        have hfin : (Finset.univ : Finset (Fin 3)) = {j_base, j_left, j_right} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hbl hbr hlr x
        rw [hfin, Finset.sum_insert (by simp [hbl, hbr]), Finset.sum_insert (by simp [hlr]),
            Finset.sum_singleton] at hdiff
        change p2 - L.vertex ρ = (-intPairing (F.ray r_base) (p2 - L.vertex ρ)) • e_up +
            ((-intPairing (F.ray r_left) (p2 - L.vertex ρ)) • F.edgeStep ρ j_left +
             (-intPairing (F.ray r_right) (p2 - L.vertex ρ)) • F.edgeStep ρ j_right) at hdiff
        rw [hpair_base, hpair_left, hpair_right] at hdiff
        ext idx
        have := congrFun hdiff idx
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg, neg_zero,
          one_mul, zero_mul, zero_add] at this ⊢
        linarith
      have hp2_mem : toReal p2 ∈ L.toSet := by rw [hp2_eq]; exact h_height1_right
      have hq_mem : toReal q ∈ L.toSet := by
        have hc_r : (1 : ℝ) ≤ (c_right : ℝ) := by exact_mod_cast hcr_pos
        have hc_pos_r : (0 : ℝ) < (c_right : ℝ) := by linarith
        have hcomb : toReal q = (c_right : ℝ)⁻¹ • toReal p1 + (1 - (c_right : ℝ)⁻¹) • toReal p2 := by
          ext idx
          simp only [q, p1, p2, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
            Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one]
          have hne : (c_right : ℝ) ≠ 0 := ne_of_gt hc_pos_r
          field_simp [hne]
          ring
        rw [hcomb]
        exact L.convex_toSet hp1_mem hp2_mem (inv_nonneg.mpr (le_of_lt hc_pos_r))
          (by have := inv_le_one_of_one_le₀ hc_r; linarith) (by ring)
      refine ⟨q, hq_mem, ?_, Or.inr (Or.inr ⟨?_, ?_⟩)⟩
      · change L.h r_base - intPairing (F.ray r_base) q = 2
        dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, L.vertex_tight ρ j_base, hpair_base_eup]
        have h2 : intPairing (F.ray r_base) g_right = -c_right := by dsimp [c_right]; ring
        have h3 : intPairing (F.ray r_base) f = 1 := by linarith [hf_ht]
        rw [h2, h3]; ring
      · change L.h r_left - intPairing (F.ray r_left) q = 0
        dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, L.vertex_tight ρ j_left, hpair_left_eup, hpair_left_gr, hpair_left_f]
        ring
      · change L.h r_right - intPairing (F.ray r_right) q = 1
        dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, L.vertex_tight ρ j_right, hpair_right_eup, hpair_right_gr, hpair_right_f]
        ring

/-- Side-constrained version of `height_two_witness_at_corner`:
    if the specific side facet `r_right` reaches height `≥ 2` in `L`, then the witness `q ∈ L`
    at height `2` stays ON `r_right` (so `r_right`-slack `= 0` and `r_left`-slack `≤ 1`). -/
private lemma height_two_witness_on_side {F : SmoothFan} (L : SmoothPolytope F)
    (ρ : F.ConeIdx) (j_base j_left j_right : Fin 3)
    (hbl : j_base ≠ j_left) (hbr : j_base ≠ j_right) (hlr : j_left ≠ j_right)
    (h_height1_left :
      toReal (L.vertex ρ + F.edgeStep ρ j_base + F.edgeStep ρ j_left) ∈ L.toSet)
    (h_reach2_right : ∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
      2 ≤ L.h (F.coneRays ρ j_base) - intPairing (F.ray (F.coneRays ρ j_base)) w ∧
      intPairing (F.ray (F.coneRays ρ j_right)) w = L.h (F.coneRays ρ j_right)) :
    ∃ q : Fin 3 → ℤ, toReal q ∈ L.toSet ∧
      L.h (F.coneRays ρ j_base) - intPairing (F.ray (F.coneRays ρ j_base)) q = 2 ∧
      L.h (F.coneRays ρ j_left) - intPairing (F.ray (F.coneRays ρ j_left)) q ≤ 1 ∧
      L.h (F.coneRays ρ j_right) - intPairing (F.ray (F.coneRays ρ j_right)) q = 0 := by
  let r_base := F.coneRays ρ j_base
  let r_left := F.coneRays ρ j_left
  let r_right := F.coneRays ρ j_right
  let e_up := F.edgeStep ρ j_base
  by_cases hlen : 2 ≤ L.edgeLength ρ j_base
  · let q := L.vertex ρ + (2 : ℤ) • e_up
    have hq_mem : toReal q ∈ L.toSet := by
      have hℓ_r : (2 : ℝ) ≤ (L.edgeLength ρ j_base : ℝ) := by exact_mod_cast hlen
      have hℓ_pos : (0 : ℝ) < (L.edgeLength ρ j_base : ℝ) := by linarith
      have hcomb : toReal q
          = (1 - 2 / (L.edgeLength ρ j_base : ℝ)) • toReal (L.vertex ρ)
            + (2 / (L.edgeLength ρ j_base : ℝ)) • toReal (L.vertex (F.adj ρ j_base)) := by
        rw [L.vertex_adj_eq ρ j_base]
        ext idx
        simp only [q, e_up, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
        have hne : (L.edgeLength ρ j_base : ℝ) ≠ 0 := ne_of_gt hℓ_pos
        field_simp [hne]; ring
      rw [hcomb]
      refine L.convex_toSet (L.vertex_mem ρ) (L.vertex_mem (F.adj ρ j_base)) ?_ ?_ (by ring)
      · have : 2 / (L.edgeLength ρ j_base : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr hℓ_r; linarith
      · exact div_nonneg (by norm_num) (le_of_lt hℓ_pos)
    refine ⟨q, hq_mem, ?_, ?_, ?_⟩
    · dsimp only [q, e_up]
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight ρ j_base,
          F.intPairing_coneRay_edgeStep ρ j_base j_base]; simp
    · dsimp only [q, e_up]
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight ρ j_left,
          F.intPairing_coneRay_edgeStep ρ j_left j_base]; simp [hbl.symm]
    · dsimp only [q, e_up]
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight ρ j_right,
          F.intPairing_coneRay_edgeStep ρ j_right j_base]; simp [hbr.symm]
  · have hℓ1 : L.edgeLength ρ j_base = 1 := by have := L.edgeLength_pos ρ j_base; omega
    let ν := F.adj ρ j_base
    obtain ⟨m_cap, m_left, m_right, hcl, hcr, hlr', hm_left, hm_right, _, _, hf_eq, _, _⟩ :=
      adj_cone_data F ρ hbl hbr hlr
    let v := L.vertex ν
    have hv_eq : v = L.vertex ρ + e_up := by
      dsimp [v, ν, e_up]; rw [L.vertex_adj_eq ρ j_base, hℓ1, one_smul]
    let f := F.edgeStep ν m_cap
    let g_left := F.edgeStep ν m_left
    have hf_ht : -intPairing (F.ray r_base) f = -1 := by
      dsimp only [f, ν, r_base]
      rw [hf_eq, intPairing_neg_right, F.intPairing_coneRay_edgeStep ρ j_base j_base]
      simp
    have hpair_left_gl : intPairing (F.ray r_left) g_left = -1 := by
      dsimp only [r_left, g_left, ν]; rw [← hm_left, F.intPairing_coneRay_edgeStep]; simp
    have hpair_left_f : intPairing (F.ray r_left) f = 0 := by
      dsimp only [r_left, f, ν]; rw [← hm_left, F.intPairing_coneRay_edgeStep]; simp [hcl.symm]
    have hpair_right_gl : intPairing (F.ray r_right) g_left = 0 := by
      dsimp only [r_right, g_left, ν]; rw [← hm_right, F.intPairing_coneRay_edgeStep]; simp [hlr'.symm]
    have hpair_right_f : intPairing (F.ray r_right) f = 0 := by
      dsimp only [r_right, f, ν]; rw [← hm_right, F.intPairing_coneRay_edgeStep]; simp [hcr.symm]
    have hpair_base_eup : intPairing (F.ray r_base) e_up = -1 := by
      dsimp only [r_base, e_up]; rw [F.intPairing_coneRay_edgeStep]; simp
    have hpair_left_eup : intPairing (F.ray r_left) e_up = 0 := by
      dsimp only [r_left, e_up]; rw [F.intPairing_coneRay_edgeStep]; simp [hbl.symm]
    have hpair_right_eup : intPairing (F.ray r_right) e_up = 0 := by
      dsimp only [r_right, e_up]; rw [F.intPairing_coneRay_edgeStep]; simp [hbr.symm]
    let c_left : ℤ := -intPairing (F.ray r_base) g_left
    -- Because `w` is tight on `r_right`, `α m_right = 0`, forcing `c_left ≥ 1`!
    have hcl_pos : 1 ≤ c_left := by
      obtain ⟨w, hw_mem, hw_ht, hw_right⟩ := h_reach2_right
      have hexp := F.expand_in_edgeBasis ν (w - v)
      let α : Fin 3 → ℤ := fun m => -intPairing (F.ray (F.coneRays ν m)) (w - v)
      have hα_nonneg : ∀ m, 0 ≤ α m := fun m => by
        dsimp [α]; rw [intPairing_sub_right, L.vertex_tight ν m]
        have hle := hw_mem (F.coneRays ν m); rw [pairing_toReal] at hle
        have hz : intPairing (F.ray (F.coneRays ν m)) w ≤ L.h (F.coneRays ν m) := by exact_mod_cast hle
        omega
      have hα_right : α m_right = 0 := by
        dsimp [α]; rw [intPairing_sub_right, L.vertex_tight ν m_right, hm_right, hw_right]; ring
      have hsum_eq : w - v = α m_cap • f + α m_left • g_left := by
        have hperm : ∀ G : Fin 3 → (Fin 3 → ℤ),
            ∑ m : Fin 3, G m = G m_cap + G m_left + G m_right := by
          intro G
          have hfin : (Finset.univ : Finset (Fin 3)) = {m_cap, m_left, m_right} := by
            ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
            exact fin3_exhaust hcl hcr hlr' x
          rw [hfin, Finset.sum_insert (by simp [hcl, hcr]), Finset.sum_insert (by simp [hlr']),
              Finset.sum_singleton, add_assoc]
        have h0 := hexp.trans (hperm _)
        simpa [α, f, g_left, hα_right] using h0
      have hht_diff : 1 ≤ -intPairing (F.ray r_base) (w - v) := by
        rw [intPairing_sub_right, hv_eq, intPairing_add_right, hpair_base_eup]
        have ht : intPairing (F.ray r_base) (L.vertex ρ) = L.h r_base := L.vertex_tight ρ j_base
        dsimp only [r_base] at ht ⊢; omega
      rw [hsum_eq, intPairing_add_right, intPairing_smul_right, intPairing_smul_right] at hht_diff
      have hcalc : -intPairing (F.ray r_base) f * α m_cap + c_left * α m_left ≥ 1 := by
        dsimp [c_left]; linarith
      rw [hf_ht] at hcalc
      have h0 := hα_nonneg m_cap
      have h1 := hα_nonneg m_left
      nlinarith
    let p1 := v + g_left
    let p2 := v + g_left + c_left • f
    let q := v + g_left + (c_left - 1) • f
    have hp1_mem : toReal p1 ∈ L.toSet := L.first_step_mem ν m_left
    have hp2_eq : p2 = L.vertex ρ + e_up + F.edgeStep ρ j_left := by
      have hdiff := F.expand_in_edgeBasis ρ (p2 - L.vertex ρ)
      have hsub_p2 : p2 - L.vertex ρ = e_up + g_left + c_left • f := by
        dsimp only [p2]; rw [hv_eq]; abel
      have hpair_base : intPairing (F.ray r_base) (p2 - L.vertex ρ) = -1 := by
        rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right, hpair_base_eup]
        have h2 : intPairing (F.ray r_base) g_left = -c_left := by dsimp [c_left]; ring
        have h3 : intPairing (F.ray r_base) f = 1 := by linarith [hf_ht]
        rw [h2, h3]; ring
      have hpair_left : intPairing (F.ray r_left) (p2 - L.vertex ρ) = -1 := by
        rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
            hpair_left_eup, hpair_left_gl, hpair_left_f]
        ring
      have hpair_right : intPairing (F.ray r_right) (p2 - L.vertex ρ) = 0 := by
        rw [hsub_p2, intPairing_add_right, intPairing_add_right, intPairing_smul_right,
            hpair_right_eup, hpair_right_gl, hpair_right_f]
        ring
      have hfin : (Finset.univ : Finset (Fin 3)) = {j_base, j_left, j_right} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin3_exhaust hbl hbr hlr x
      rw [hfin, Finset.sum_insert (by simp [hbl, hbr]), Finset.sum_insert (by simp [hlr]),
          Finset.sum_singleton] at hdiff
      change p2 - L.vertex ρ = (-intPairing (F.ray r_base) (p2 - L.vertex ρ)) • e_up +
          ((-intPairing (F.ray r_left) (p2 - L.vertex ρ)) • F.edgeStep ρ j_left +
           (-intPairing (F.ray r_right) (p2 - L.vertex ρ)) • F.edgeStep ρ j_right) at hdiff
      rw [hpair_base, hpair_left, hpair_right] at hdiff
      ext idx
      have := congrFun hdiff idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, neg_neg, neg_zero,
        one_mul, zero_mul, add_zero] at this ⊢
      linarith
    have hp2_mem : toReal p2 ∈ L.toSet := by rw [hp2_eq]; exact h_height1_left
    have hq_mem : toReal q ∈ L.toSet := by
      have hc_r : (1 : ℝ) ≤ (c_left : ℝ) := by exact_mod_cast hcl_pos
      have hc_pos_r : (0 : ℝ) < (c_left : ℝ) := by linarith
      have hcomb : toReal q = (c_left : ℝ)⁻¹ • toReal p1 + (1 - (c_left : ℝ)⁻¹) • toReal p2 := by
        ext idx
        simp only [q, p1, p2, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
          Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_one]
        have hne : (c_left : ℝ) ≠ 0 := ne_of_gt hc_pos_r
        field_simp [hne]; ring
      rw [hcomb]
      exact L.convex_toSet hp1_mem hp2_mem (inv_nonneg.mpr (le_of_lt hc_pos_r))
        (by have := inv_le_one_of_one_le₀ hc_r; linarith) (by ring)
    refine ⟨q, hq_mem, ?_, ?_, ?_⟩
    · change L.h r_base - intPairing (F.ray r_base) q = 2
      dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
          intPairing_smul_right, L.vertex_tight ρ j_base, hpair_base_eup]
      have h2 : intPairing (F.ray r_base) g_left = -c_left := by dsimp [c_left]; ring
      have h3 : intPairing (F.ray r_base) f = 1 := by linarith [hf_ht]
      rw [h2, h3]; ring
    · change L.h r_left - intPairing (F.ray r_left) q ≤ 1
      dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
          intPairing_smul_right, L.vertex_tight ρ j_left, hpair_left_eup, hpair_left_gl, hpair_left_f]
      dsimp only [r_left]; omega
    · change L.h r_right - intPairing (F.ray r_right) q = 0
      dsimp only [q]; rw [hv_eq, intPairing_add_right, intPairing_add_right, intPairing_add_right,
          intPairing_smul_right, L.vertex_tight ρ j_right, hpair_right_eup, hpair_right_gl, hpair_right_f]
      ring

/-- Standalone determinant lemma for sheared permutation matrices,
    kept outside large proof contexts to avoid heartbeat bloat. -/
private lemma det_sheared_perm_abs_one (k u w : Fin 3) (hku : k ≠ u) (hkw : k ≠ w) (huw : u ≠ w) :
    |(Matrix.of ![fun j : Fin 3 => if j = k then (1 : ℤ) else 0,
                  fun j : Fin 3 => (if j = k then (1 : ℤ) else 0) + (if j = u then 1 else 0),
                  fun j : Fin 3 => if j = w then (1 : ℤ) else 0]).det| = 1 := by
  fin_cases k <;> fin_cases u <;> fin_cases w <;> simp_all [Matrix.det_fin_three]

/-- Factor-level geometric properties near an incident unit triangle on facet `k`
    (with other two axes `a, b` and common hypotenuse ray `w_hyp` with slope `b_slope ≥ 1`):
    (i) `L` contains the full height-1 triangle `{(1, y, t) | y, t ≥ 0, y + t ≤ a_L + b_slope}`
    (ii) `L` contains `(2, 1, 1)` (i.e. `p_σ + 2 e_k + e_a + e_b`)
    (iii) if side `u_{σ, b}` (resp. `u_{σ, a}`) reaches height 2 in `L`, then `L` contains
          `(2, 1, 0)` (resp. `(2, 0, 1)`). -/
lemma factor_props_of_unit_triangle {F : SmoothFan} (L : SmoothPolytope F)

    (σ : F.ConeIdx) (k a b : Fin 3) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (w_hyp : F.RayIdx)
    (hwa : ∃ m : Fin 3, F.coneRays (F.adj σ a) m = w_hyp)
    (hwb : ∃ m : Fin 3, F.coneRays (F.adj σ b) m = w_hyp)
    (hw_ne : ∀ l : Fin 3, F.coneRays σ l ≠ w_hyp)
    (hw_ea : intPairing (F.ray w_hyp) (F.edgeStep σ a) = 1)
    (hw_eb : intPairing (F.ray w_hyp) (F.edgeStep σ b) = 1)
    (hL_int : Reaches L (F.coneRays σ k))
    (hb_pos : 1 ≤ -intPairing (F.ray w_hyp) (F.edgeStep σ k)) :
    let b_slope : ℤ := -intPairing (F.ray w_hyp) (F.edgeStep σ k)
    let a_L := L.edgeLength σ a
    (L.edgeLength σ b = a_L) ∧
    (∀ y t : ℤ, 0 ≤ y → 0 ≤ t → y + t ≤ a_L + b_slope →
      toReal (L.vertex σ + F.edgeStep σ k + y • F.edgeStep σ a + t • F.edgeStep σ b) ∈ L.toSet) ∧
    (toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a + F.edgeStep σ b) ∈ L.toSet) ∧
    ((∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
        2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
        intPairing (F.ray (F.coneRays σ b)) w = L.h (F.coneRays σ b)) →
      toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a) ∈ L.toSet) ∧
    ((∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
        2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
        intPairing (F.ray (F.coneRays σ a)) w = L.h (F.coneRays σ a)) →
      toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ b) ∈ L.toSet) := by
  let b_slope : ℤ := -intPairing (F.ray w_hyp) (F.edgeStep σ k)
  let a_L := L.edgeLength σ a
  have haL_pos : 1 ≤ a_L := L.edgeLength_pos σ a
  -- First compute `L.h w_hyp - ⟨w_hyp, L.vertex σ⟩ = a_L` from `τ_a`
  obtain ⟨m_wa, hm_wa⟩ := hwa
  obtain ⟨m_wb, hm_wb⟩ := hwb
  have hwh_val : L.h w_hyp - intPairing (F.ray w_hyp) (L.vertex σ) = a_L := by
    have ht := L.vertex_tight (F.adj σ a) m_wa
    rw [hm_wa, L.vertex_adj_eq σ a, intPairing_add_right, intPairing_smul_right, hw_ea] at ht
    dsimp [a_L]; linarith
  have hℓb_eq : L.edgeLength σ b = a_L := by
    have ht := L.vertex_tight (F.adj σ b) m_wb
    rw [hm_wb, L.vertex_adj_eq σ b, intPairing_add_right, intPairing_smul_right, hw_eb] at ht
    linarith
  -- Compute leaving steps from `τ_a` and `τ_b`!
  obtain ⟨opp_a, mk_a, mb_a, hopp_mk_a, hopp_mb_a, hmk_mb_a, hmk_a, hmb_a, hopp_ne_a,
    _, _, hstep_mk_a, hstep_mb_a⟩ := adj_cone_data F σ hka.symm hab hkb
  obtain ⟨opp_b, mk_b, ma_b, hopp_mk_b, hopp_ma_b, hmk_ma_b, hmk_b, hma_b, hopp_ne_b,
    _, _, hstep_mk_b, hstep_ma_b⟩ := adj_cone_data F σ hkb.symm hab.symm hka
  have hopp_a_eq : F.coneRays (F.adj σ a) opp_a = w_hyp := by
    rcases fin3_exhaust hopp_mk_a hopp_mb_a hmk_mb_a m_wa with h | h | h
    · rw [← h, hm_wa]
    · exfalso; exact hw_ne k (by rw [← hmk_a, ← h, hm_wa])
    · exfalso; exact hw_ne b (by rw [← hmb_a, ← h, hm_wa])
  have hopp_b_eq : F.coneRays (F.adj σ b) opp_b = w_hyp := by
    rcases fin3_exhaust hopp_mk_b hopp_ma_b hmk_ma_b m_wb with h | h | h
    · rw [← h, hm_wb]
    · exfalso; exact hw_ne k (by rw [← hmk_b, ← h, hm_wb])
    · exfalso; exact hw_ne a (by rw [← hma_b, ← h, hm_wb])
  -- The three corners of the height-1 triangle lie in `L`!
  have htri0 : toReal (L.vertex σ + F.edgeStep σ k) ∈ L.toSet := L.first_step_mem σ k
  have htri1 : toReal (L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ a) ∈ L.toSet := by
    have h1 := L.first_step_mem (F.adj σ a) mk_a
    have heq : L.vertex (F.adj σ a) + F.edgeStep (F.adj σ a) mk_a
        = L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ a := by
      rw [L.vertex_adj_eq σ a, hstep_mk_a, hopp_a_eq]
      ext idx; simp [a_L, b_slope]; ring
    rwa [heq] at h1
  have htri2 : toReal (L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ b) ∈ L.toSet := by
    have h1 := L.first_step_mem (F.adj σ b) mk_b
    have heq : L.vertex (F.adj σ b) + F.edgeStep (F.adj σ b) mk_b
        = L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ b := by
      rw [L.vertex_adj_eq σ b, hℓb_eq, hstep_mk_b, hopp_b_eq]
      ext idx; simp [a_L, b_slope]; ring
    rwa [heq] at h1
  -- Hence EVERY lattice point `(1, y, t)` with `y, t ≥ 0, y + t ≤ a_L + b_slope` lies in `L`!
  have h_tri1 : ∀ y t : ℤ, 0 ≤ y → 0 ≤ t → y + t ≤ a_L + b_slope →
      toReal (L.vertex σ + F.edgeStep σ k + y • F.edgeStep σ a + t • F.edgeStep σ b) ∈ L.toSet := by
    intro y t hy ht hyt
    let S : ℝ := ((a_L + b_slope : ℤ) : ℝ)
    have hS_pos : 0 < S := by
      have : (2 : ℤ) ≤ a_L + b_slope := by linarith
      have : (2 : ℝ) ≤ S := by dsimp [S]; exact_mod_cast this
      linarith
    let w1 : ℝ := (y : ℝ) / S
    let w2 : ℝ := (t : ℝ) / S
    let w0 : ℝ := 1 - w1 - w2
    have hw1 : 0 ≤ w1 := div_nonneg (by exact_mod_cast hy) (le_of_lt hS_pos)
    have hw2 : 0 ≤ w2 := div_nonneg (by exact_mod_cast ht) (le_of_lt hS_pos)
    have hw0 : 0 ≤ w0 := by
      have hyt_r : (y : ℝ) + (t : ℝ) ≤ S := by dsimp [S]; exact_mod_cast hyt
      dsimp [w0, w1, w2]
      have : ((y : ℝ) + (t : ℝ)) / S ≤ 1 := (div_le_one hS_pos).mpr hyt_r
      linarith [add_div (y : ℝ) (t : ℝ) S]
    have hcomb : toReal (L.vertex σ + F.edgeStep σ k + y • F.edgeStep σ a + t • F.edgeStep σ b)
        = w0 • toReal (L.vertex σ + F.edgeStep σ k)
          + w1 • toReal (L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ a)
          + w2 • toReal (L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ b) := by
      ext idx
      simp only [w0, w1, w2, S, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul]
      have hne : ((a_L : ℝ) + (b_slope : ℝ)) ≠ 0 := by
        have hS_ne : S ≠ 0 := ne_of_gt hS_pos
        dsimp [S] at hS_ne
        exact_mod_cast hS_ne
      field_simp [hne]
      ring
    rw [hcomb]
    have h01 : (w0 + w1) • (if w0 + w1 = 0 then toReal (L.vertex σ + F.edgeStep σ k) else
        (w0 / (w0 + w1)) • toReal (L.vertex σ + F.edgeStep σ k)
        + (w1 / (w0 + w1)) • toReal (L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ a))
        = w0 • toReal (L.vertex σ + F.edgeStep σ k)
          + w1 • toReal (L.vertex σ + F.edgeStep σ k + (a_L + b_slope) • F.edgeStep σ a) := by
      by_cases h01z : w0 + w1 = 0
      · have hw0z : w0 = 0 := by linarith
        have hw1z : w1 = 0 := by linarith
        simp [h01z, hw0z, hw1z]
      · rw [ite_eq_right h01z, smul_add, smul_smul, smul_smul,
            mul_div_cancel₀ _ h01z, mul_div_cancel₀ _ h01z]
    rw [← h01]
    refine L.convex_toSet ?_ htri2 (add_nonneg hw0 hw1) hw2 (by dsimp [w0]; ring)
    by_cases h01z : w0 + w1 = 0
    · rw [ite_eq_left h01z]; exact htri0
    · rw [ite_eq_right h01z]
      have hpos01 : 0 < w0 + w1 := lt_of_le_of_ne (add_nonneg hw0 hw1) (Ne.symm h01z)
      exact L.convex_toSet htri0 htri1
        (div_nonneg hw0 (le_of_lt hpos01)) (div_nonneg hw1 (le_of_lt hpos01))
        (by rw [← add_div, div_self h01z])
  -- Now obtain height-2 witnesses at all 3 base corners `σ`, `adj σ a`, `adj σ b`!
  obtain ⟨ρ_max, hρ_max⟩ := hL_int
  have hreach2 : ∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
      2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w :=
    ⟨L.vertex ρ_max, L.vertex_mem ρ_max, hρ_max⟩
  -- Witness 3 (from `σ`): `y + t ≤ 1` (i.e. `Y_3 ≥ H - 1`)
  have hw3_ex := height_two_witness_at_corner L σ k a b hka hkb hab
    (by
      have := h_tri1 1 0 (by norm_num) (by norm_num) (by omega)
      simpa [one_smul, zero_smul, add_zero] using this)
    (by
      have := h_tri1 0 1 (by norm_num) (by norm_num) (by omega)
      simpa [one_smul, zero_smul, add_zero] using this)
    hreach2
  obtain ⟨q3, hq3_mem, hq3_ht, hq3_sl⟩ := hw3_ex
  -- Witness 1 (from `τ_a = adj σ a`): `t + Y_3 ≤ 1` (i.e. `Y_1 = y ≥ H - 1`)
  have hτa_h1_mb : toReal (L.vertex (F.adj σ a) + F.edgeStep (F.adj σ a) mk_a +
      F.edgeStep (F.adj σ a) mb_a) ∈ L.toSet := by
    have heq : L.vertex (F.adj σ a) + F.edgeStep (F.adj σ a) mk_a + F.edgeStep (F.adj σ a) mb_a
        = L.vertex σ + F.edgeStep σ k + (a_L + b_slope - 1) • F.edgeStep σ a + (1 : ℤ) • F.edgeStep σ b := by
      rw [L.vertex_adj_eq σ a, hstep_mk_a, hstep_mb_a, hopp_a_eq, hw_eb]
      ext idx; simp [a_L, b_slope]; ring
    rw [heq]
    exact h_tri1 (a_L + b_slope - 1) 1 (by omega) (by norm_num) (by omega)
  have hτa_h1_opp : toReal (L.vertex (F.adj σ a) + F.edgeStep (F.adj σ a) mk_a +
      F.edgeStep (F.adj σ a) opp_a) ∈ L.toSet := by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hf_a, _, _⟩ := adj_cone_data F σ hka.symm hab hkb
    have heq : L.vertex (F.adj σ a) + F.edgeStep (F.adj σ a) mk_a + F.edgeStep (F.adj σ a) opp_a
        = L.vertex σ + F.edgeStep σ k + (a_L + b_slope - 1) • F.edgeStep σ a + (0 : ℤ) • F.edgeStep σ b := by
      have hopp_eq' : F.edgeStep (F.adj σ a) opp_a = -F.edgeStep σ a := by
        -- Directly verify via pairings on `adj σ a`!
        have hexp := F.expand_in_edgeBasis (F.adj σ a) (-F.edgeStep σ a)
        have hc : ∀ idx : Fin 3, -intPairing (F.ray (F.coneRays (F.adj σ a) idx)) (-F.edgeStep σ a)
            = if idx = opp_a then 1 else 0 := by
          intro idx
          rcases fin3_exhaust hopp_mk_a hopp_mb_a hmk_mb_a idx with rfl | rfl | rfl
          · rw [ite_eq_left rfl, hopp_a_eq]
            have : intPairing (F.ray w_hyp) (-F.edgeStep σ a) = -intPairing (F.ray w_hyp) (F.edgeStep σ a) := by
              simp [intPairing, Finset.sum_neg_distrib]
            rw [this, hw_ea]; norm_num
          · rw [ite_eq_right hopp_mk_a.symm, hmk_a]
            have : intPairing (F.ray (F.coneRays σ k)) (-F.edgeStep σ a) = -intPairing (F.ray (F.coneRays σ k)) (F.edgeStep σ a) := by
              simp [intPairing, Finset.sum_neg_distrib]
            rw [this, F.intPairing_coneRay_edgeStep σ k a, ite_eq_right hka]; norm_num
          · rw [ite_eq_right hopp_mb_a.symm, hmb_a]
            have : intPairing (F.ray (F.coneRays σ b)) (-F.edgeStep σ a) = -intPairing (F.ray (F.coneRays σ b)) (F.edgeStep σ a) := by
              simp [intPairing, Finset.sum_neg_distrib]
            rw [this, F.intPairing_coneRay_edgeStep σ b a, ite_eq_right hab.symm]; norm_num
        rw [hexp]; simp [hc]
      rw [L.vertex_adj_eq σ a, hstep_mk_a, hopp_a_eq, hopp_eq']
      ext idx; simp [a_L, b_slope]; ring
    rw [heq]
    exact h_tri1 (a_L + b_slope - 1) 0 (by omega) (by norm_num) (by omega)
  have hw1_ex := height_two_witness_at_corner L (F.adj σ a) mk_a opp_a mb_a
    hopp_mk_a.symm hmk_mb_a hopp_mb_a hτa_h1_opp hτa_h1_mb
    (by rwa [hmk_a])
  obtain ⟨q1, hq1_mem, hq1_ht, hq1_sl⟩ := hw1_ex
  rw [hmk_a] at hq1_ht
  rw [hopp_a_eq, hmb_a] at hq1_sl
  -- Witness 2 (from `τ_b = adj σ b`): `y + Y_3 ≤ 1` (i.e. `Y_2 = t ≥ H - 1`)
  have hτb_h1_ma : toReal (L.vertex (F.adj σ b) + F.edgeStep (F.adj σ b) mk_b +
      F.edgeStep (F.adj σ b) ma_b) ∈ L.toSet := by
    have heq : L.vertex (F.adj σ b) + F.edgeStep (F.adj σ b) mk_b + F.edgeStep (F.adj σ b) ma_b
        = L.vertex σ + F.edgeStep σ k + (1 : ℤ) • F.edgeStep σ a + (a_L + b_slope - 1) • F.edgeStep σ b := by
      rw [L.vertex_adj_eq σ b, hℓb_eq, hstep_mk_b, hstep_ma_b, hopp_b_eq, hw_ea]
      ext idx; simp [a_L, b_slope]; ring
    rw [heq]
    exact h_tri1 1 (a_L + b_slope - 1) (by norm_num) (by omega) (by omega)
  have hτb_h1_opp : toReal (L.vertex (F.adj σ b) + F.edgeStep (F.adj σ b) mk_b +
      F.edgeStep (F.adj σ b) opp_b) ∈ L.toSet := by
    have heq : L.vertex (F.adj σ b) + F.edgeStep (F.adj σ b) mk_b + F.edgeStep (F.adj σ b) opp_b
        = L.vertex σ + F.edgeStep σ k + (0 : ℤ) • F.edgeStep σ a + (a_L + b_slope - 1) • F.edgeStep σ b := by
      have hopp_eq' : F.edgeStep (F.adj σ b) opp_b = -F.edgeStep σ b := by
        have hexp := F.expand_in_edgeBasis (F.adj σ b) (-F.edgeStep σ b)
        have hc : ∀ idx : Fin 3, -intPairing (F.ray (F.coneRays (F.adj σ b) idx)) (-F.edgeStep σ b)
            = if idx = opp_b then 1 else 0 := by
          intro idx
          rcases fin3_exhaust hopp_mk_b hopp_ma_b hmk_ma_b idx with rfl | rfl | rfl
          · rw [ite_eq_left rfl, hopp_b_eq]
            have : intPairing (F.ray w_hyp) (-F.edgeStep σ b) = -intPairing (F.ray w_hyp) (F.edgeStep σ b) := by
              simp [intPairing, Finset.sum_neg_distrib]
            rw [this, hw_eb]; norm_num
          · rw [ite_eq_right hopp_mk_b.symm, hmk_b]
            have : intPairing (F.ray (F.coneRays σ k)) (-F.edgeStep σ b) = -intPairing (F.ray (F.coneRays σ k)) (F.edgeStep σ b) := by
              simp [intPairing, Finset.sum_neg_distrib]
            rw [this, F.intPairing_coneRay_edgeStep σ k b, ite_eq_right hkb]; norm_num
          · rw [ite_eq_right hopp_ma_b.symm, hma_b]
            have : intPairing (F.ray (F.coneRays σ a)) (-F.edgeStep σ b) = -intPairing (F.ray (F.coneRays σ a)) (F.edgeStep σ b) := by
              simp [intPairing, Finset.sum_neg_distrib]
            rw [this, F.intPairing_coneRay_edgeStep σ a b, ite_eq_right hab]; norm_num
        rw [hexp]; simp [hc]
      rw [L.vertex_adj_eq σ b, hℓb_eq, hstep_mk_b, hopp_b_eq, hopp_eq']
      ext idx; simp [a_L, b_slope]; ring
    rw [heq]
    exact h_tri1 0 (a_L + b_slope - 1) (by norm_num) (by omega) (by omega)
  have hw2_ex := height_two_witness_at_corner L (F.adj σ b) mk_b opp_b ma_b
    hopp_mk_b.symm hmk_ma_b hopp_ma_b hτb_h1_opp hτb_h1_ma
    (by rwa [hmk_b])
  obtain ⟨q2, hq2_mem, hq2_ht, hq2_sl⟩ := hw2_ex
  rw [hmk_b] at hq2_ht
  rw [hopp_b_eq, hma_b] at hq2_sl
  -- Express slack triples `(Y1, Y2, Y3)` for any height-2 lattice point `q`
  let H : ℤ := a_L + 2 * b_slope
  have hH_ge3 : 3 ≤ H := by dsimp [H]; omega
  have h_sl_sum : ∀ q : Fin 3 → ℤ,
      L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) q = 2 →
      (L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q) +
      (L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q) +
      (L.h w_hyp - intPairing (F.ray w_hyp) q) = H := by
    intro q hq_ht
    have hexp := F.expand_in_edgeBasis σ (q - L.vertex σ)
    have hfin : (Finset.univ : Finset (Fin 3)) = {k, a, b} := by
      ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      exact fin3_exhaust hka hkb hab x
    rw [hfin, Finset.sum_insert (by simp [hka, hkb]), Finset.sum_insert (by simp [hab]),
        Finset.sum_singleton] at hexp
    have hpair_k : -intPairing (F.ray (F.coneRays σ k)) (q - L.vertex σ) = 2 := by
      rw [intPairing_sub_right, L.vertex_tight σ k]; omega
    have hpair_w : intPairing (F.ray w_hyp) (q - L.vertex σ)
        = -2 * b_slope + (-intPairing (F.ray (F.coneRays σ a)) (q - L.vertex σ))
          + (-intPairing (F.ray (F.coneRays σ b)) (q - L.vertex σ)) := by
      conv_lhs => rw [hexp]
      simp only [intPairing_add_right, intPairing_smul_right, hpair_k, hw_ea, hw_eb]
      have hwk : intPairing (F.ray w_hyp) (F.edgeStep σ k) = -b_slope := by dsimp [b_slope]; ring
      rw [hwk]; ring
    rw [intPairing_sub_right, intPairing_sub_right, intPairing_sub_right,
        L.vertex_tight σ a, L.vertex_tight σ b] at hpair_w
    dsimp [H]; linarith
  -- Now prove `(2, 1, 1) ∈ L` by evaluating each ray `i : Σ.RayIdx` against the best of `q1, q2, q3`!
  have h211_mem : toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a + F.edgeStep σ b) ∈ L.toSet := by
    intro i
    rw [pairing_toReal]
    apply Int.cast_le.mpr
    -- Write `intPairing (Σ.ray i) q` for any height-2 point `q` in terms of `Y1(q), Y2(q), Y3(q)`
    let w_k := intPairing (F.ray i) (F.edgeStep σ k)
    let w_a := intPairing (F.ray i) (F.edgeStep σ a)
    let w_b := intPairing (F.ray i) (F.edgeStep σ b)
    let base_val := intPairing (F.ray i) (L.vertex σ) + 2 * w_k
    have hval : ∀ q : Fin 3 → ℤ,
        L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) q = 2 →
        intPairing (F.ray i) q = base_val
          + w_a * (L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q)
          + w_b * (L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q) := by
      intro q hq_ht
      have hexp := F.expand_in_edgeBasis σ (q - L.vertex σ)
      have hfin : (Finset.univ : Finset (Fin 3)) = {k, a, b} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin3_exhaust hka hkb hab x
      rw [hfin, Finset.sum_insert (by simp [hka, hkb]), Finset.sum_insert (by simp [hab]),
          Finset.sum_singleton] at hexp
      have hq_eq : q = L.vertex σ + (2 : ℤ) • F.edgeStep σ k
          + (L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q) • F.edgeStep σ a
          + (L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q) • F.edgeStep σ b := by
        have hk : -intPairing (F.ray (F.coneRays σ k)) (q - L.vertex σ) = 2 := by
          rw [intPairing_sub_right, L.vertex_tight σ k]; omega
        have ha : -intPairing (F.ray (F.coneRays σ a)) (q - L.vertex σ)
            = L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q := by
          rw [intPairing_sub_right, L.vertex_tight σ a]; ring
        have hb : -intPairing (F.ray (F.coneRays σ b)) (q - L.vertex σ)
            = L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q := by
          rw [intPairing_sub_right, L.vertex_tight σ b]; ring
        rw [hk, ha, hb] at hexp
        ext idx
        have := congrFun hexp idx
        simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at this ⊢
        linarith
      conv_lhs => rw [hq_eq]
      simp only [intPairing_add_right, intPairing_smul_right, base_val, w_k, w_a, w_b]
      ring
    -- We want `base_val + w_a + w_b ≤ L.h i`!
    have htarget_eq : intPairing (F.ray i)
        (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a + F.edgeStep σ b)
        = base_val + w_a + w_b := by
      simp only [intPairing_add_right, intPairing_smul_right, base_val, w_k, w_a, w_b]
    rw [htarget_eq]
    -- Pull upper bounds `≤ L.h i` from `q1, q2, q3`!
    have hq1_le : intPairing (F.ray i) q1 ≤ L.h i := by
      have := hq1_mem i; rw [pairing_toReal] at this; exact_mod_cast this
    have hq2_le : intPairing (F.ray i) q2 ≤ L.h i := by
      have := hq2_mem i; rw [pairing_toReal] at this; exact_mod_cast this
    have hq3_le : intPairing (F.ray i) q3 ≤ L.h i := by
      have := hq3_mem i; rw [pairing_toReal] at this; exact_mod_cast this
    rw [hval q1 hq1_ht] at hq1_le
    rw [hval q2 hq2_ht] at hq2_le
    rw [hval q3 hq3_ht] at hq3_le
    -- Case-split on the maximum of `(w_a, w_b, 0)`! (Since `α_1 = w_a, α_2 = w_b, α_3 = 0`!)
    have hs1 := h_sl_sum q1 hq1_ht
    have hs2 := h_sl_sum q2 hq2_ht
    have hs3 := h_sl_sum q3 hq3_ht
    -- In `q1`, `(Y3, Y2) ∈ {(0,0), (1,0), (0,1)}` so `Y1 = H - Y2 - Y3`!
    -- In `q2`, `(Y3, Y1) ∈ {(0,0), (1,0), (0,1)}` so `Y2 = H - Y1 - Y3`!
    -- In `q3`, `(Y1, Y2) ∈ {(0,0), (1,0), (0,1)}`!
    by_cases h1 : w_a ≥ w_b ∧ w_a ≥ 0
    · -- Max is `w_a`: compare with `q1`!
      rcases hq1_sl with ⟨h3, h2⟩ | ⟨h3, h2⟩ | ⟨h3, h2⟩ <;>
        nlinarith only [h1.1, h1.2, hH_ge3, hs1, hq1_le, h3, h2]
    · by_cases h2 : w_b ≥ w_a ∧ w_b ≥ 0
      · -- Max is `w_b`: compare with `q2`!
        rcases hq2_sl with ⟨h3, h1'⟩ | ⟨h3, h1'⟩ | ⟨h3, h1'⟩ <;>
          nlinarith only [h2.1, h2.2, hH_ge3, hs2, hq2_le, h3, h1']
      · -- Max is `0` (so `w_a ≤ 0` and `w_b ≤ 0`): compare with `q3`!
        have hwa0 : w_a ≤ 0 := by omega
        have hwb0 : w_b ≤ 0 := by omega
        rcases hq3_sl with ⟨h1', h2'⟩ | ⟨h1', h2'⟩ | ⟨h1', h2'⟩ <;>
          nlinarith only [hwa0, hwb0, hq3_le, h1', h2']
  -- Side `b` (`t = 0`) reaching height 2 ⇒ `(2, 1, 0) ∈ L`!
  have h210_of_b : (∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
      2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
      intPairing (F.ray (F.coneRays σ b)) w = L.h (F.coneRays σ b)) →
      toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a) ∈ L.toSet := by
    intro hreach_b
    -- Witness near `(2, 0, 0)` on `t = 0` from corner `σ`: `y ≤ 1`!
    obtain ⟨p_lo, hp_lo_mem, hp_lo_ht, hp_lo_y, hp_lo_t⟩ :=
      height_two_witness_on_side L σ k a b hka hkb hab
        (by
          have := h_tri1 1 0 (by norm_num) (by norm_num) (by omega)
          simpa [one_smul, zero_smul, add_zero] using this)
        hreach_b
    -- Witness near `(2, H, 0)` on `t = 0` from corner `τ_a`: `Y3 ≤ 1` and `t = 0`, so `y ≥ H - 1 ≥ 2`!
    obtain ⟨p_hi, hp_hi_mem, hp_hi_ht, hp_hi_w, hp_hi_t⟩ :=
      height_two_witness_on_side L (F.adj σ a) mk_a opp_a mb_a
        hopp_mk_a.symm hmk_mb_a hopp_mb_a hτa_h1_opp
        (by rwa [hmk_a, hmb_a])
    rw [hmk_a] at hp_hi_ht
    rw [hopp_a_eq] at hp_hi_w
    rw [hmb_a] at hp_hi_t
    let y_lo : ℤ := L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) p_lo
    let y_hi : ℤ := L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) p_hi
    have hy_lo_nonneg : 0 ≤ y_lo := by
      have := hp_lo_mem (F.coneRays σ a); rw [pairing_toReal] at this
      have : intPairing (F.ray (F.coneRays σ a)) p_lo ≤ L.h (F.coneRays σ a) := by exact_mod_cast this
      dsimp [y_lo]; omega
    have hy_lo_le : y_lo ≤ 1 := hp_lo_y
    have hy_hi_ge : 2 ≤ y_hi := by
      have := h_sl_sum p_hi hp_hi_ht
      dsimp [y_hi]; omega
    -- Express `p_lo` and `p_hi` in `σ`'s edge basis: they lie on the line `x = 2, t = 0`!
    have h_line_eq : ∀ q : Fin 3 → ℤ,
        L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) q = 2 →
        L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q = 0 →
        q = L.vertex σ + (2 : ℤ) • F.edgeStep σ k +
            (L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q) • F.edgeStep σ a := by
      intro q hht htb
      have hexp := F.expand_in_edgeBasis σ (q - L.vertex σ)
      have hfin : (Finset.univ : Finset (Fin 3)) = {k, a, b} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin3_exhaust hka hkb hab x
      rw [hfin, Finset.sum_insert (by simp [hka, hkb]), Finset.sum_insert (by simp [hab]),
          Finset.sum_singleton] at hexp
      have hk' : -intPairing (F.ray (F.coneRays σ k)) (q - L.vertex σ) = 2 := by
        rw [intPairing_sub_right, L.vertex_tight σ k]; omega
      have hb' : -intPairing (F.ray (F.coneRays σ b)) (q - L.vertex σ) = 0 := by
        rw [intPairing_sub_right, L.vertex_tight σ b]; omega
      have ha' : -intPairing (F.ray (F.coneRays σ a)) (q - L.vertex σ)
          = L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q := by
        rw [intPairing_sub_right, L.vertex_tight σ a]; ring
      rw [hk', ha', hb'] at hexp
      ext idx
      have := congrFun hexp idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, add_zero] at this ⊢
      linarith
    have hplo_eq := h_line_eq p_lo hp_lo_ht hp_lo_t
    have hphi_eq := h_line_eq p_hi hp_hi_ht hp_hi_t
    -- Convex combination of `p_lo` (`y_lo ≤ 1`) and `p_hi` (`y_hi ≥ 2`) gives `(2, 1, 0)`!
    let den : ℝ := (y_hi : ℝ) - (y_lo : ℝ)
    have hden_pos : 0 < den := by
      have : (1 : ℤ) ≤ y_hi - y_lo := by omega
      have : (1 : ℝ) ≤ den := by dsimp [den]; exact_mod_cast this
      linarith
    let t1 : ℝ := ((y_hi : ℝ) - 1) / den
    let t2 : ℝ := (1 - (y_lo : ℝ)) / den
    have ht1 : 0 ≤ t1 := div_nonneg (by
      have h2 : (2 : ℝ) ≤ (y_hi : ℝ) := by exact_mod_cast hy_hi_ge
      linarith) (le_of_lt hden_pos)
    have ht2 : 0 ≤ t2 := div_nonneg (by
      have h1 : (y_lo : ℝ) ≤ 1 := by exact_mod_cast hy_lo_le
      linarith) (le_of_lt hden_pos)
    have hcomb : toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a)
        = t1 • toReal p_lo + t2 • toReal p_hi := by
      rw [hplo_eq, hphi_eq]
      ext idx
      simp only [t1, t2, den, y_lo, y_hi, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
      have hne : ((L.h (F.coneRays σ a) : ℝ) - (intPairing (F.ray (F.coneRays σ a)) p_hi : ℝ)) -
          ((L.h (F.coneRays σ a) : ℝ) - (intPairing (F.ray (F.coneRays σ a)) p_lo : ℝ)) ≠ 0 := by
        simpa [den, y_hi, y_lo] using ne_of_gt hden_pos
      field_simp [hne]
      ring
    rw [hcomb]
    exact L.convex_toSet hp_lo_mem hp_hi_mem ht1 ht2 (by
      have hne : (y_hi : ℝ) - (y_lo : ℝ) ≠ 0 := ne_of_gt hden_pos
      dsimp [t1, t2, den]; rw [← add_div]; field_simp [hne]; ring)
  -- Symmetrically, side `a` (`y = 0`) reaching height 2 ⇒ `(2, 0, 1) ∈ L`!
  have h201_of_a : (∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
      2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
      intPairing (F.ray (F.coneRays σ a)) w = L.h (F.coneRays σ a)) →
      toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ b) ∈ L.toSet := by
    intro hreach_a
    obtain ⟨p_lo, hp_lo_mem, hp_lo_ht, hp_lo_t, hp_lo_y⟩ :=
      height_two_witness_on_side L σ k b a hkb hka hab.symm
        (by
          have := h_tri1 0 1 (by norm_num) (by norm_num) (by omega)
          simpa [one_smul, zero_smul, add_zero] using this)
        hreach_a
    obtain ⟨p_hi, hp_hi_mem, hp_hi_ht, hp_hi_w, hp_hi_y⟩ :=
      height_two_witness_on_side L (F.adj σ b) mk_b opp_b ma_b
        hopp_mk_b.symm hmk_ma_b hopp_ma_b hτb_h1_opp
        (by rwa [hmk_b, hma_b])
    rw [hmk_b] at hp_hi_ht
    rw [hopp_b_eq] at hp_hi_w
    rw [hma_b] at hp_hi_y
    let t_lo : ℤ := L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) p_lo
    let t_hi : ℤ := L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) p_hi
    have ht_lo_le : t_lo ≤ 1 := hp_lo_t
    have ht_hi_ge : 2 ≤ t_hi := by
      have := h_sl_sum p_hi hp_hi_ht
      dsimp [t_hi]; omega
    have h_line_eq : ∀ q : Fin 3 → ℤ,
        L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) q = 2 →
        L.h (F.coneRays σ a) - intPairing (F.ray (F.coneRays σ a)) q = 0 →
        q = L.vertex σ + (2 : ℤ) • F.edgeStep σ k +
            (L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q) • F.edgeStep σ b := by
      intro q hht hta
      have hexp := F.expand_in_edgeBasis σ (q - L.vertex σ)
      have hfin : (Finset.univ : Finset (Fin 3)) = {k, a, b} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin3_exhaust hka hkb hab x
      rw [hfin, Finset.sum_insert (by simp [hka, hkb]), Finset.sum_insert (by simp [hab]),
          Finset.sum_singleton] at hexp
      have hk' : -intPairing (F.ray (F.coneRays σ k)) (q - L.vertex σ) = 2 := by
        rw [intPairing_sub_right, L.vertex_tight σ k]; omega
      have ha' : -intPairing (F.ray (F.coneRays σ a)) (q - L.vertex σ) = 0 := by
        rw [intPairing_sub_right, L.vertex_tight σ a]; omega
      have hb' : -intPairing (F.ray (F.coneRays σ b)) (q - L.vertex σ)
          = L.h (F.coneRays σ b) - intPairing (F.ray (F.coneRays σ b)) q := by
        rw [intPairing_sub_right, L.vertex_tight σ b]; ring
      rw [hk', ha', hb'] at hexp
      ext idx
      have := congrFun hexp idx
      simp only [Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, zero_mul, zero_add] at this ⊢
      linarith
    have hplo_eq := h_line_eq p_lo hp_lo_ht hp_lo_y
    have hphi_eq := h_line_eq p_hi hp_hi_ht hp_hi_y
    let den : ℝ := (t_hi : ℝ) - (t_lo : ℝ)
    have hden_pos : 0 < den := by
      have : (1 : ℤ) ≤ t_hi - t_lo := by omega
      have : (1 : ℝ) ≤ den := by dsimp [den]; exact_mod_cast this
      linarith
    let s1 : ℝ := ((t_hi : ℝ) - 1) / den
    let s2 : ℝ := (1 - (t_lo : ℝ)) / den
    have hs1 : 0 ≤ s1 := div_nonneg (by
      have h2 : (2 : ℝ) ≤ (t_hi : ℝ) := by exact_mod_cast ht_hi_ge
      linarith) (le_of_lt hden_pos)
    have hs2 : 0 ≤ s2 := div_nonneg (by
      have h1 : (t_lo : ℝ) ≤ 1 := by exact_mod_cast ht_lo_le
      linarith) (le_of_lt hden_pos)
    have hcomb : toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ b)
        = s1 • toReal p_lo + s2 • toReal p_hi := by
      rw [hplo_eq, hphi_eq]
      ext idx
      simp only [s1, s2, den, t_lo, t_hi, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
        Int.cast_add, Int.cast_mul, Int.cast_sub, Int.cast_ofNat]
      have hne : ((L.h (F.coneRays σ b) : ℝ) - (intPairing (F.ray (F.coneRays σ b)) p_hi : ℝ)) -
          ((L.h (F.coneRays σ b) : ℝ) - (intPairing (F.ray (F.coneRays σ b)) p_lo : ℝ)) ≠ 0 := by
        simpa [den, t_hi, t_lo] using ne_of_gt hden_pos
      field_simp [hne]; ring
    rw [hcomb]
    exact L.convex_toSet hp_lo_mem hp_hi_mem hs1 hs2 (by
      have hne : (t_hi : ℝ) - (t_lo : ℝ) ≠ 0 := ne_of_gt hden_pos
      dsimp [s1, s2, den]; rw [← add_div]; field_simp [hne]; ring)
  exact ⟨hℓb_eq, h_tri1, h211_mem, h210_of_b, h201_of_a⟩

/-- Core incident-unit-triangle engine: given an incident unit triangle on facet `k`
    (with other two axes `a, b` and common hypotenuse ray `w_hyp` with slope `b_slope ≥ 1`),
    construct a matching unimodular sheared box in BOTH `P` and `Q` with opposite corner
    coordinates `≤ 2`. -/
lemma matching_box_of_unit_triangle {F : SmoothFan} (P Q : SmoothPolytope F)

    (σ : F.ConeIdx) (k a b : Fin 3) (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (w_hyp : F.RayIdx)
    (hwa : ∃ m : Fin 3, F.coneRays (F.adj σ a) m = w_hyp)
    (hwb : ∃ m : Fin 3, F.coneRays (F.adj σ b) m = w_hyp)
    (hw_ne : ∀ l : Fin 3, F.coneRays σ l ≠ w_hyp)
    (hw_ea : intPairing (F.ray w_hyp) (F.edgeStep σ a) = 1)
    (hw_eb : intPairing (F.ray w_hyp) (F.edgeStep σ b) = 1)
    (hP_int : Reaches P (F.coneRays σ k)) (hQ_int : Reaches Q (F.coneRays σ k))
    (hb_pos : 1 ≤ -intPairing (F.ray w_hyp) (F.edgeStep σ k)) :
    ∃ v : Fin 3 → Fin 3 → ℤ,
      |(Matrix.of (fun j c => v j c)).det| = 1 ∧
      (∀ x ∈ latticeBox v, toReal (P.vertex σ) + x ∈ P.toSet) ∧
      (∀ x ∈ latticeBox v, toReal (Q.vertex σ) + x ∈ Q.toSet) ∧
      ∀ j : Fin 3, -intPairing (F.ray (F.coneRays σ j)) (boxDiag v) ≤ (if j = k then 2 else 1) := by
  let b_slope : ℤ := -intPairing (F.ray w_hyp) (F.edgeStep σ k)
  -- Apply `factor_props_of_unit_triangle` to BOTH `P` and `Q`!
  obtain ⟨_, hP_tri1, hP_211, hP_210, hP_201⟩ :=
    factor_props_of_unit_triangle P σ k a b hka hkb hab w_hyp hwa hwb hw_ne hw_ea hw_eb hP_int hb_pos
  obtain ⟨_, hQ_tri1, hQ_211, hQ_210, hQ_201⟩ :=
    factor_props_of_unit_triangle Q σ k a b hka hkb hab w_hyp hwa hwb hw_ne hw_ea hw_eb hQ_int hb_pos
  -- Select a COMMON side (`b` or `a`) reaching height 2 in BOTH `P` and `Q`!
  -- Look at the adjacent cone `ν = adj σ k` and its two non-cap edge steps `g_a, g_b` (fan-only!).
  obtain ⟨m_cap, m_a, m_b, hca, hcb, hab', hm_a, hm_b, _, _, hf_eq, _, _⟩ :=
    adj_cone_data F σ hka hkb hab
  let c_a : ℤ := -intPairing (F.ray (F.coneRays σ k)) (F.edgeStep (F.adj σ k) m_a)
  let c_b : ℤ := -intPairing (F.ray (F.coneRays σ k)) (F.edgeStep (F.adj σ k) m_b)
  -- Helper: if `c_a ≥ 1`, then side `b` reaches height 2 in EVERY factor `L` with `Reaches L (F.coneRays σ k)`!
  have h_side_b_of_ca : 1 ≤ c_a → ∀ (L : SmoothPolytope F),
      (∀ y t : ℤ, 0 ≤ y → 0 ≤ t → y + t ≤ L.edgeLength σ a + b_slope →
        toReal (L.vertex σ + F.edgeStep σ k + y • F.edgeStep σ a + t • F.edgeStep σ b) ∈ L.toSet) →
      ∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
        2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
        intPairing (F.ray (F.coneRays σ b)) w = L.h (F.coneRays σ b) := by
    intro hca_pos L hL_tri
    by_cases hlen : 2 ≤ L.edgeLength σ k
    · let q := L.vertex σ + (2 : ℤ) • F.edgeStep σ k
      have hq_mem : toReal q ∈ L.toSet := by
        have hℓ_r : (2 : ℝ) ≤ (L.edgeLength σ k : ℝ) := by exact_mod_cast hlen
        have hℓ_pos : (0 : ℝ) < (L.edgeLength σ k : ℝ) := by linarith
        have hcomb : toReal q = (1 - 2 / (L.edgeLength σ k : ℝ)) • toReal (L.vertex σ) +
            (2 / (L.edgeLength σ k : ℝ)) • toReal (L.vertex (F.adj σ k)) := by
          rw [L.vertex_adj_eq σ k]; ext idx
          simp only [q, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          have hne : (L.edgeLength σ k : ℝ) ≠ 0 := ne_of_gt hℓ_pos; field_simp [hne]; ring
        rw [hcomb]
        refine L.convex_toSet (L.vertex_mem σ) (L.vertex_mem (F.adj σ k)) ?_ ?_ (by ring)
        · have : 2 / (L.edgeLength σ k : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr hℓ_r; linarith
        · exact div_nonneg (by norm_num) (le_of_lt hℓ_pos)
      refine ⟨q, hq_mem, ?_, ?_⟩
      · dsimp only [q]
        rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ k,
            F.intPairing_coneRay_edgeStep σ k k]; simp
      · dsimp only [q]
        rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ b,
            F.intPairing_coneRay_edgeStep σ b k]; simp [hkb.symm]
    · -- `L.edgeLength σ k = 1`: `v + g_a ∈ L` has height `1 + c_a ≥ 2` and stays on side `b`!
      have hℓ1 : L.edgeLength σ k = 1 := by have := L.edgeLength_pos σ k; omega
      let q := L.vertex (F.adj σ k) + F.edgeStep (F.adj σ k) m_a
      refine ⟨q, L.first_step_mem (F.adj σ k) m_a, ?_, ?_⟩
      · dsimp only [q]
        rw [L.vertex_adj_eq σ k, hℓ1, one_smul]
        simp only [intPairing_add_right, L.vertex_tight σ k,
          F.intPairing_coneRay_edgeStep σ k k, ↓reduceIte]
        dsimp [c_a] at hca_pos; omega
      · dsimp [q]
        rw [intPairing_add_right, ← hm_b, L.vertex_tight (F.adj σ k) m_b,
            F.intPairing_coneRay_edgeStep (F.adj σ k) m_b m_a, ite_eq_right hab'.symm, add_zero]
  have h_side_a_of_cb : 1 ≤ c_b → ∀ (L : SmoothPolytope F),
      ∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
        2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
        intPairing (F.ray (F.coneRays σ a)) w = L.h (F.coneRays σ a) := by
    intro hcb_pos L
    by_cases hlen : 2 ≤ L.edgeLength σ k
    · let q := L.vertex σ + (2 : ℤ) • F.edgeStep σ k
      have hq_mem : toReal q ∈ L.toSet := by
        have hℓ_r : (2 : ℝ) ≤ (L.edgeLength σ k : ℝ) := by exact_mod_cast hlen
        have hℓ_pos : (0 : ℝ) < (L.edgeLength σ k : ℝ) := by linarith
        have hcomb : toReal q = (1 - 2 / (L.edgeLength σ k : ℝ)) • toReal (L.vertex σ) +
            (2 / (L.edgeLength σ k : ℝ)) • toReal (L.vertex (F.adj σ k)) := by
          rw [L.vertex_adj_eq σ k]; ext idx
          simp only [q, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
          have hne : (L.edgeLength σ k : ℝ) ≠ 0 := ne_of_gt hℓ_pos; field_simp [hne]; ring
        rw [hcomb]
        refine L.convex_toSet (L.vertex_mem σ) (L.vertex_mem (F.adj σ k)) ?_ ?_ (by ring)
        · have : 2 / (L.edgeLength σ k : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr hℓ_r; linarith
        · exact div_nonneg (by norm_num) (le_of_lt hℓ_pos)
      refine ⟨q, hq_mem, ?_, ?_⟩
      · dsimp only [q]
        rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ k,
            F.intPairing_coneRay_edgeStep σ k k]; simp
      · dsimp only [q]
        rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ a,
            F.intPairing_coneRay_edgeStep σ a k]; simp [hka.symm]
    · have hℓ1 : L.edgeLength σ k = 1 := by have := L.edgeLength_pos σ k; omega
      let q := L.vertex (F.adj σ k) + F.edgeStep (F.adj σ k) m_b
      refine ⟨q, L.first_step_mem (F.adj σ k) m_b, ?_, ?_⟩
      · dsimp only [q]
        rw [L.vertex_adj_eq σ k, hℓ1, one_smul]
        simp only [intPairing_add_right, L.vertex_tight σ k,
          F.intPairing_coneRay_edgeStep σ k k, ↓reduceIte]
        dsimp [c_b] at hcb_pos; omega
      · dsimp [q]
        rw [intPairing_add_right, ← hm_a, L.vertex_tight (F.adj σ k) m_a,
            F.intPairing_coneRay_edgeStep (F.adj σ k) m_a m_b, ite_eq_right hab', add_zero]
  -- Helper: given a sheared box `![e_k, e_k + e_u, e_v]` with `{k, u, v} = Fin 3`,
  -- its determinant has `|det| = 1` and its diagonal is `2 e_k + e_u + e_v`!
  have h_sheared_box : ∀ (u w_ax : Fin 3) (hku : k ≠ u) (hkw : k ≠ w_ax) (huw : u ≠ w_ax),
      (toReal (P.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ u) ∈ P.toSet) →
      (toReal (Q.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ u) ∈ Q.toSet) →
      ∃ v : Fin 3 → Fin 3 → ℤ,
        |(Matrix.of (fun j c => v j c)).det| = 1 ∧
        (∀ x ∈ latticeBox v, toReal (P.vertex σ) + x ∈ P.toSet) ∧
        (∀ x ∈ latticeBox v, toReal (Q.vertex σ) + x ∈ Q.toSet) ∧
        ∀ j : Fin 3, -intPairing (F.ray (F.coneRays σ j)) (boxDiag v) ≤ (if j = k then 2 else 1) := by
    intro u w_ax hku hkw huw hP_210' hQ_210'
    let v : Fin 3 → Fin 3 → ℤ := ![F.edgeStep σ k, F.edgeStep σ k + F.edgeStep σ u, F.edgeStep σ w_ax]
    have hdet : |(Matrix.of (fun j c => v j c)).det| = 1 := by
      -- Express `Matrix.of v = C * Matrix.of (edgeStep σ)` where `|det C| = 1`!
      let C : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![
        fun j => if j = k then 1 else 0,
        fun j => (if j = k then 1 else 0) + (if j = u then 1 else 0),
        fun j => if j = w_ax then 1 else 0]
      have hmul : Matrix.of (fun j c => v j c) = C * Matrix.of (fun j c => F.edgeStep σ j c) := by
        ext r c
        have hfin : (Finset.univ : Finset (Fin 3)) = {k, u, w_ax} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hku hkw huw x
        fin_cases r <;>
        · simp only [Matrix.mul_apply, Matrix.of_apply, C, v, Matrix.cons_val_zero,
            Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
            Pi.add_apply]
          rw [hfin, Finset.sum_insert (by simp [hku, hkw]), Finset.sum_insert (by simp [huw]),
              Finset.sum_singleton]
          simp [hku, hku.symm, hkw, hkw.symm, huw, huw.symm]
      have hC_det : |C.det| = 1 := det_sheared_perm_abs_one k u w_ax hku hkw huw
      rw [hmul, Matrix.det_mul, abs_mul, hC_det, F.edgeBasis_unimod σ, one_mul]
    have h_corners_in : ∀ (L : SmoothPolytope F),
        (∀ y t : ℤ, 0 ≤ y → 0 ≤ t → y + t ≤ L.edgeLength σ a + b_slope →
          toReal (L.vertex σ + F.edgeStep σ k + y • F.edgeStep σ a + t • F.edgeStep σ b) ∈ L.toSet) →
        toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ a + F.edgeStep σ b) ∈ L.toSet →
        toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ u) ∈ L.toSet →
        ∀ x ∈ latticeBox v, toReal (L.vertex σ) + x ∈ L.toSet := by
      intro L hL_tri hL_211' hL_210'
      have huw_cases : (u = a ∧ w_ax = b) ∨ (u = b ∧ w_ax = a) := by
        rcases fin3_exhaust hka hkb hab u with rfl | rfl | rfl
        · exact absurd rfl hku
        · rcases fin3_exhaust hka hkb hab w_ax with rfl | rfl | rfl
          · exact absurd rfl hkw
          · exact absurd rfl huw
          · exact Or.inl ⟨rfl, rfl⟩
        · rcases fin3_exhaust hka hkb hab w_ax with rfl | rfl | rfl
          · exact absurd rfl hkw
          · exact Or.inr ⟨rfl, rfl⟩
          · exact absurd rfl huw
      have hLa : 1 ≤ L.edgeLength σ a := L.edgeLength_pos σ a
      have h_tri_uw : ∀ y t : ℤ, 0 ≤ y → 0 ≤ t → y + t ≤ L.edgeLength σ a + b_slope →
          toReal (L.vertex σ + F.edgeStep σ k + y • F.edgeStep σ u + t • F.edgeStep σ w_ax) ∈ L.toSet := by
        intro y t hy ht hyt
        rcases huw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hL_tri y t hy ht hyt
        · have h := hL_tri t y ht hy (by linarith)
          convert h using 2; ext idx; simp; ring
      have h211_uw : toReal (L.vertex σ + (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ u + F.edgeStep σ w_ax) ∈ L.toSet := by
        rcases huw_cases with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hL_211'
        · convert hL_211' using 2; ext idx; simp; ring
      refine translate_latticeBox_subset_of_corners L.convex_toSet (toReal (L.vertex σ)) v
        (L.vertex_mem σ) ?_ ?_ ?_ ?_ ?_ ?_ ?_
      · -- `(1, 0, 0)`
        simpa [v, toReal_add] using L.first_step_mem σ k
      · -- `(1, 1, 0)`
        have h := h_tri_uw 1 0 (by norm_num) (by norm_num) (by omega)
        convert h using 1; ext idx; simp [v, toReal]; ring
      · -- `(0, 0, 1)`
        simpa [v, toReal_add] using L.first_step_mem σ w_ax
      · -- `(2, 1, 0)`
        convert hL_210' using 1; ext idx; simp [v, toReal]; ring
      · -- `(1, 0, 1)`
        have h := h_tri_uw 0 1 (by norm_num) (by norm_num) (by omega)
        convert h using 1; ext idx; simp [v, toReal]
      · -- `(1, 1, 1)`
        have h := h_tri_uw 1 1 (by norm_num) (by norm_num) (by omega)
        convert h using 1; ext idx; simp [v, toReal]; ring
      · -- `(2, 1, 1)`
        convert h211_uw using 1; ext idx; simp [v, toReal]; ring
    refine ⟨v, hdet, h_corners_in P hP_tri1 hP_211 hP_210', h_corners_in Q hQ_tri1 hQ_211 hQ_210', ?_⟩
    intro j
    have hdiag : boxDiag v = (2 : ℤ) • F.edgeStep σ k + F.edgeStep σ u + F.edgeStep σ w_ax := by
      ext idx; simp [boxDiag, Fin.sum_univ_three, v]; ring
    rw [hdiag, intPairing_add_right, intPairing_add_right, intPairing_smul_right]
    rcases fin3_exhaust hku hkw huw j with rfl | rfl | rfl
    · simp [F.intPairing_coneRay_edgeStep, hku, hkw]
    · simp [F.intPairing_coneRay_edgeStep, hku.symm, huw]
    · simp [F.intPairing_coneRay_edgeStep, hkw.symm, huw.symm]
  -- Dispatch on the common side!
  by_cases hca_pos : 1 ≤ c_a
  · exact h_sheared_box a b hka hkb hab
      (hP_210 (h_side_b_of_ca hca_pos P hP_tri1))
      (hQ_210 (h_side_b_of_ca hca_pos Q hQ_tri1))
  · by_cases hcb_pos : 1 ≤ c_b
    · exact h_sheared_box b a hkb hka hab.symm
        (hP_201 (h_side_a_of_cb hcb_pos P))
        (hQ_201 (h_side_a_of_cb hcb_pos Q))
    · -- Neither `c_a ≥ 1` nor `c_b ≥ 1`: then NEITHER `P` nor `Q` can have leaving edge length `1`!
      -- (If `L.edgeLength σ k = 1`, `L` reaching height 2 forces `c_a ≥ 1 ∨ c_b ≥ 1`, contradiction!)
      have hlen_ge2 : ∀ (L : SmoothPolytope F), Reaches L (F.coneRays σ k) → 2 ≤ L.edgeLength σ k := by
        intro L hL_int
        by_contra hlt
        have hℓ1 : L.edgeLength σ k = 1 := by have := L.edgeLength_pos σ k; omega
        obtain ⟨ρ_max, hρ_max⟩ := hL_int
        let ν := F.adj σ k
        let v_top := L.vertex ν
        have hv_eq : v_top = L.vertex σ + F.edgeStep σ k := by
          dsimp [v_top, ν]; rw [L.vertex_adj_eq σ k, hℓ1, one_smul]
        have hexp := F.expand_in_edgeBasis ν (L.vertex ρ_max - v_top)
        let α : Fin 3 → ℤ := fun m => -intPairing (F.ray (F.coneRays ν m)) (L.vertex ρ_max - v_top)
        have hα_nonneg : ∀ m, 0 ≤ α m := fun m => by
          dsimp [α]; rw [intPairing_sub_right, L.vertex_tight ν m]
          have := L.vertex_le ρ_max (F.coneRays ν m); omega
        have hfin : (Finset.univ : Finset (Fin 3)) = {m_cap, m_a, m_b} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hca hcb hab' x
        rw [hfin, Finset.sum_insert (by simp [hca, hcb]), Finset.sum_insert (by simp [hab']),
            Finset.sum_singleton] at hexp
        have hf_ht : intPairing (F.ray (F.coneRays σ k)) (F.edgeStep ν m_cap) = 1 := by
          rw [hf_eq]
          have : intPairing (F.ray (F.coneRays σ k)) (-F.edgeStep σ k)
              = -intPairing (F.ray (F.coneRays σ k)) (F.edgeStep σ k) := by
            simp [intPairing, Finset.sum_neg_distrib]
          rw [this, F.intPairing_coneRay_edgeStep σ k k, ite_eq_left rfl]; norm_num
        have hht_diff : 1 ≤ -intPairing (F.ray (F.coneRays σ k)) (L.vertex ρ_max - v_top) := by
          rw [intPairing_sub_right, hv_eq, intPairing_add_right, L.vertex_tight σ k,
              F.intPairing_coneRay_edgeStep σ k k, ite_eq_left rfl]; omega
        rw [hexp, intPairing_add_right, intPairing_add_right,
            intPairing_smul_right, intPairing_smul_right, intPairing_smul_right, hf_ht] at hht_diff
        have h0 := hα_nonneg m_cap
        have h1 := hα_nonneg m_a
        have h2 := hα_nonneg m_b
        dsimp [c_a, c_b] at hca_pos hcb_pos
        dsimp [α] at h0 h1 h2
        nlinarith
      -- Both `P` and `Q` have `edgeLength σ k ≥ 2`, so `(2, 0, 0)` lies in both on side `b`!
      have h_both_b : ∀ (L : SmoothPolytope F), Reaches L (F.coneRays σ k) →
          ∃ w : Fin 3 → ℤ, toReal w ∈ L.toSet ∧
            2 ≤ L.h (F.coneRays σ k) - intPairing (F.ray (F.coneRays σ k)) w ∧
            intPairing (F.ray (F.coneRays σ b)) w = L.h (F.coneRays σ b) := by
        intro L hL_int
        have hlen := hlen_ge2 L hL_int
        let q := L.vertex σ + (2 : ℤ) • F.edgeStep σ k
        have hq_mem : toReal q ∈ L.toSet := by
          have hℓ_r : (2 : ℝ) ≤ (L.edgeLength σ k : ℝ) := by exact_mod_cast hlen
          have hℓ_pos : (0 : ℝ) < (L.edgeLength σ k : ℝ) := by linarith
          have hcomb : toReal q = (1 - 2 / (L.edgeLength σ k : ℝ)) • toReal (L.vertex σ) +
              (2 / (L.edgeLength σ k : ℝ)) • toReal (L.vertex (F.adj σ k)) := by
            rw [L.vertex_adj_eq σ k]; ext idx
            simp only [q, toReal, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Int.cast_add, Int.cast_mul, Int.cast_ofNat]
            have hne : (L.edgeLength σ k : ℝ) ≠ 0 := ne_of_gt hℓ_pos; field_simp [hne]; ring
          rw [hcomb]
          refine L.convex_toSet (L.vertex_mem σ) (L.vertex_mem (F.adj σ k)) ?_ ?_ (by ring)
          · have : 2 / (L.edgeLength σ k : ℝ) ≤ 1 := (div_le_one hℓ_pos).mpr hℓ_r; linarith
          · exact div_nonneg (by norm_num) (le_of_lt hℓ_pos)
        refine ⟨q, hq_mem, ?_, ?_⟩
        · dsimp only [q]
          rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ k,
              F.intPairing_coneRay_edgeStep σ k k]; simp
        · dsimp only [q]
          rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ b,
              F.intPairing_coneRay_edgeStep σ b k]; simp [hkb.symm]
      exact h_sheared_box a b hka hkb hab
        (hP_210 (h_both_b P hP_int))
        (hQ_210 (h_both_b Q hQ_int))

end CommonFan
