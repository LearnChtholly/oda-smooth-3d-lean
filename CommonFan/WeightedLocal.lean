import CommonFan.BoxCovering
import CommonFan.LocalCriterion

noncomputable section
open scoped Pointwise
namespace CommonFan

variable {d : ℕ} {I J : Type*} [Fintype I] [Fintype J]

/-- Lemma 3 in arbitrary dimension. The fan is represented by its complete
    collection of normal cones. The depth inequality is written with the
    two support values evaluated at the corresponding vertices. -/
theorem weighted_local_criterion {R : Type*} [Fintype R]
    (P Q : Set (Space d)) (hP : Convex ℝ P) (hQ : Convex ℝ Q) (z : Space d)
    (p q : J → Space d) (ray : J → R → Space d)
    (complete : ∀ u : Space d, ∃ j, ∃ a : R → ℝ, (∀ r, 0 ≤ a r) ∧ u = ∑ r, a r • ray j r)
    (v : J → I → Fin d → ℤ) (w : J → I → ℝ)
    (hw : ∀ j i, 0 ≤ w j i) (hr : ∀ j, RankCondition (fun i => toReal (v j i)) (w j))
    (boxes : ∀ j (b : I → ℝ), (∀ i, 0 ≤ b i ∧ b i ≤ w j i) →
      p j + ∑ i, b i • toReal (v j i) ∈ P ∧ q j + ∑ i, b i • toReal (v j i) ∈ Q)
    (depth : ∀ j r, -pairing (ray j r) (∑ i, w j i • toReal (v j i)) ≤
      pairing (ray j r) (p j) + pairing (ray j r) (q j) - pairing (ray j r) z) :
    ∀ x : Space d, ∃ m : Fin d → ℤ, ∃ y ∈ P, z-y ∈ Q ∧ y + toReal m = x := by
  classical
  let c := fun j => p j + q j + ∑ i, w j i • toReal (v j i)
  have hh : z ∈ convexHull ℝ (Set.range c) := by
    by_contra hn
    have hcomp := (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f,a,hfa,hfz⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range c)) hcomp.isClosed hn
    let u : Space d := fun k => f (Pi.single k 1)
    have hf (y : Space d) : f y = pairing u y := by
      have hy : y = ∑ k, y k • Pi.single k (1 : ℝ) := by ext k; simp [Pi.single_apply]
      conv_lhs => rw [hy]
      rw [map_sum]; simp [pairing,u,map_smul,smul_eq_mul,mul_comm]
    obtain ⟨j,b,hb,h⟩ := complete u
    have hs : pairing u z ≤ pairing u (c j) := by
      rw [h,pairing_sum_left,pairing_sum_left]
      refine Finset.sum_le_sum fun r _ => ?_
      rw [pairing_smul_left,pairing_smul_left]
      apply mul_le_mul_of_nonneg_left _ (hb r)
      dsimp [c]
      rw [pairing_add_right,pairing_add_right]
      linarith only [depth j r]
    have hc := hfa (c j) (subset_convexHull ℝ _ ⟨j,rfl⟩)
    rw [hf] at hc hfz
    exact (not_lt_of_ge hs) (lt_trans hc hfz)
  obtain ⟨lam,hl,hs,he⟩ := mem_convexHull_range_iff_exists_weights c hh
  intro x
  obtain ⟨m,b,hb,hm⟩ := average_covers v w hw hr lam hl hs p x
  refine ⟨m,_,hP.sum_mem (fun j _ => hl j) hs (fun j _ => (boxes j (b j) (hb j)).1),?_,hm⟩
  have heq : z - ∑ j, lam j • (p j + ∑ i, b j i • toReal (v j i)) =
      ∑ j, lam j • (q j + ∑ i, (w j i - b j i) • toReal (v j i)) := by
    rw [← he,← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← smul_sub]
    simp only [c,sub_smul,Finset.sum_sub_distrib]
    congr 1; abel
  rw [heq]
  exact hQ.sum_mem (fun j _ => hl j) hs fun j _ =>
    (boxes j (fun i => w j i - b j i) fun i => ⟨sub_nonneg.mpr (hb j i).2,
      sub_le_self _ (hb j i).1⟩).2

end CommonFan
