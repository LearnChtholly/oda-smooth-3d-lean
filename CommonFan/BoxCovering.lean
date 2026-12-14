import CommonFan.Zonotope
noncomputable section
open scoped Matrix Classical
open Module
namespace CommonFan

lemma basis_rank {d : ℕ} (u : Fin d → Space d) (h : (Matrix.of u).det ≠ 0) :
    RankCondition u (fun _ => 1) := by
  intro W _
  let S := Finset.univ.filter (fun i => u i ∈ W)
  let b : S → W := fun i => ⟨u i.val,(Finset.mem_filter.mp i.property).2⟩
  have li : LinearIndependent ℝ u := Matrix.linearIndependent_rows_of_det_ne_zero h
  have hli : LinearIndependent ℝ b :=
    LinearIndependent.of_comp W.subtype (li.comp (fun i : S => i.val) Subtype.val_injective)
  have hcard : S.card ≤ finrank ℝ W := by simpa using hli.fintype_card_le_finrank
  have hsum := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun i => u i ∈ W)
  rw [Finset.card_univ,Fintype.card_fin] at hsum
  simp only [Finset.sum_const,nsmul_eq_mul,mul_one]
  rw [sub_le_iff_le_add]
  exact_mod_cast (show d ≤ (Finset.univ.filter fun i => u i ∉ W).card + finrank ℝ W by
    unfold S at hcard; omega)

/-- Stability of (1) under convex Minkowski averages, with repeated labels. -/
lemma rank_average {d : ℕ} {J I : Type*} [Fintype J] [Fintype I]
    (u : J → I → Space d) (w : J → I → ℝ)
    (h : ∀ j, RankCondition (u j) (w j)) (lam : J → ℝ)
    (hl : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1) :
    RankCondition (fun p : J × I => u p.1 p.2) (fun p => lam p.1 * w p.1 p.2) := by
  intro W hW
  rw [Finset.sum_filter,Fintype.sum_prod_type]
  calc
    _ = ∑ j, lam j * ((d : ℝ) - finrank ℝ W) := by rw [← Finset.sum_mul,hs,one_mul]
    _ ≤ _ := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj := mul_le_mul_of_nonneg_left (h j W hW) (hl j)
      rw [Finset.sum_filter,Finset.mul_sum] at hj
      simpa only [mul_ite,mul_zero] using hj

/-- Weighted translates of zonotopes. Zero weights allow different numbers
    of generators to be padded to a common finite label type. -/
lemma average_covers {d : ℕ} {I J : Type*} [Fintype I] [Fintype J]
    (v : J → I → Fin d → ℤ) (w : J → I → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hr : ∀ j, RankCondition (fun i => toReal (v j i)) (w j))
    (lam : J → ℝ) (hl : ∀ j, 0 ≤ lam j) (hs : ∑ j, lam j = 1)
    (p : J → Space d) (x : Space d) :
    ∃ (m : Fin d → ℤ) (b : J → I → ℝ), (∀ j i, 0 ≤ b j i ∧ b j i ≤ w j i) ∧
      (∑ j, lam j • (p j + ∑ i, b j i • toReal (v j i))) + toReal m = x := by
  classical
  let V := fun a : J × I => v a.1 a.2
  let W := fun a : J × I => lam a.1 * w a.1 a.2
  have hW : ∀ a, 0 ≤ W a := fun a => mul_nonneg (hl _) (hw _ _)
  have hR : RankCondition (fun a => toReal (V a)) W :=
    rank_average (fun j i => toReal (v j i)) w hr lam hl hs
  let ctr := ∑ j, lam j • (p j + ∑ i, (w j i / 2) • toReal (v j i))
  obtain ⟨m,a,ha,he⟩ := weighted_zonotope_covers V W hW hR (x-ctr)
  let b (j : J) (i : I) := a (j,i) / lam j + w j i / 2
  refine ⟨m,b,?_,?_⟩
  · intro j i
    have hh : |a (j,i)| ≤ lam j * w j i / 2 := ha _
    rcases (hl j).eq_or_lt with hj|hj
    · simp [b,← hj]; constructor <;> linarith [hw j i]
    · have hu := (abs_le.mp hh).2
      have hv := (abs_le.mp hh).1
      have hy : a (j,i) / lam j ≤ w j i / 2 := (div_le_iff₀ hj).mpr (by linarith)
      have hz : -(w j i / 2) ≤ a (j,i) / lam j := (le_div_iff₀ hj).mpr (by linarith)
      unfold b; constructor <;> linarith
  · have hb (j : J) (i : I) : lam j * b j i = lam j * (w j i / 2) + a (j,i) := by
      have hh : |a (j,i)| ≤ lam j * w j i / 2 := ha _
      rcases (hl j).eq_or_lt with hj|hj
      · rw [← hj] at hh ⊢; simp at hh; simp [hh]
      · dsimp [b]; field_simp; ring
    have hsplit : (∑ j, lam j • (p j + ∑ i, b j i • toReal (v j i))) =
        ctr + ∑ a' : J × I, a a' • toReal (V a') := by
      unfold ctr
      rw [Fintype.sum_prod_type,← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [smul_add,smul_add,add_assoc,Finset.smul_sum,Finset.smul_sum,← Finset.sum_add_distrib]
      congr 1
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [smul_smul,smul_smul,hb,add_smul]
    rw [hsplit,← he]; abel

/-- Corollary of Theorem 2 for averages of full-dimensional lattice boxes. -/
theorem box_average_covers {d : ℕ} {J : Type*} [Fintype J] [DecidableEq J]
    (v : J → Fin d → Fin d → ℤ)
    (hbasis : ∀ j : J, (Matrix.of (fun k l => (v j k l : ℝ))).det ≠ 0)
    (lam : J → ℝ) (hlam_nonneg : ∀ j, 0 ≤ lam j) (hlam_sum : ∑ j : J, lam j = 1) :
    ∀ x : Fin d → ℝ, ∃ m : Fin d → ℤ, ∃ b : J → (Fin d → ℝ),
      (∀ j, b j ∈ latticeBox (v j)) ∧ (∑ j : J, lam j • b j) + toReal m = x := by
  intro x
  obtain ⟨m,b,hb,he⟩ := average_covers v (fun _ _ => 1) (fun _ _ => zero_le_one)
    (fun j => basis_rank _ (hbasis j)) lam hlam_nonneg hlam_sum (fun _ => 0) x
  refine ⟨m,fun j => ∑ i, b j i • toReal (v j i),fun j => ⟨b j,hb j,rfl⟩,?_⟩
  simpa only [zero_add] using he

end CommonFan
