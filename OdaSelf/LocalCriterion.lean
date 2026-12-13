/-
  OdaSelf/LocalCriterion.lean
  Section 1 of R160 ("The statement and the reduction to corners"):
  - Complement symmetry `D_σ - B_σ = B_σ`
  - Completeness + Hahn-Banach separation ⇒ `z ∈ conv {c_σ}`
  - Convexity ⇒ `∑ λ_σ (p_σ + B_σ) ⊆ K_z`
  - Ready to pair with Lemma 2 (`BoxCovering.lean`) ⇒ `K_z + M = M_ℝ` and `K_z ∩ M ≠ ∅`
-/
import OdaSelf.Defs
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation

noncomputable section

open scoped BigOperators Pointwise

namespace OdaSelf

/-- Symmetry of a lattice box under reflection through its diagonal: `D - B = B`. -/
lemma latticeBox_compl {d : ℕ} (v : Fin d → Fin d → ℤ) {b : Fin d → ℝ}
    (hb : b ∈ latticeBox v) :
    toReal (boxDiag v) - b ∈ latticeBox v := by
  rcases hb with ⟨c, hc, rfl⟩
  refine ⟨fun j => 1 - c j, fun j => ⟨by linarith [(hc j).2], by linarith [(hc j).1]⟩, ?_⟩
  ext k
  simp [boxDiag, toReal, Finset.sum_apply, sub_mul, Finset.sum_sub_distrib]

/-- Version-independent characterization of `convexHull ℝ (Set.range c)` for finite index type. -/
lemma mem_convexHull_range_iff_exists_weights {ι E : Type*} [Fintype ι] [DecidableEq ι]
    [AddCommGroup E] [Module ℝ E] (c : ι → E) {z : E}
    (hz : z ∈ convexHull ℝ (Set.range c)) :
    ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i : ι, lam i = 1) ∧ ∑ i : ι, lam i • c i = z := by
  let S : Set E := {x | ∃ lam : ι → ℝ, (∀ i, 0 ≤ lam i) ∧ (∑ i : ι, lam i = 1) ∧
    ∑ i : ι, lam i • c i = x}
  have hsub : Set.range c ⊆ S := by
    rintro _ ⟨i0, rfl⟩
    refine ⟨fun i => if i = i0 then 1 else 0, fun i => by dsimp only; split_ifs <;> norm_num, ?_, ?_⟩
    · simp
    · simp
  have hconv : Convex ℝ S := by
    rintro x ⟨w1, hw1, hs1, rfl⟩ y ⟨w2, hw2, hs2, rfl⟩ a b ha hb hab
    refine ⟨fun i => a * w1 i + b * w2 i, fun i => add_nonneg (mul_nonneg ha (hw1 i)) (mul_nonneg hb (hw2 i)), ?_, ?_⟩
    · calc ∑ i : ι, (a * w1 i + b * w2 i)
          = a * (∑ i : ι, w1 i) + b * (∑ i : ι, w2 i) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
        _ = a * 1 + b * 1 := by rw [hs1, hs2]
        _ = 1 := by linarith
    · calc ∑ i : ι, (a * w1 i + b * w2 i) • c i
          = ∑ i : ι, (a • (w1 i • c i) + b • (w2 i • c i)) := by
              refine Finset.sum_congr rfl fun i _ => ?_
              rw [add_smul, mul_smul, mul_smul]
        _ = a • (∑ i : ι, w1 i • c i) + b • (∑ i : ι, w2 i • c i) := by
              rw [Finset.sum_add_distrib, ← Finset.smul_sum, ← Finset.smul_sum]
  exact convexHull_min hsub hconv hz

/-- For every `w ∈ ℝ^3`, completeness of `Σ` yields a cone `σ` on which `w(z) ≤ w(c_σ)`. -/
lemma exists_cone_pairing_le {F : SmoothFan} (c : F.ConeIdx → (Fin 3 → ℝ))
    (z : Fin 3 → ℝ)
    (hcone : ∀ σ (j : Fin 3),
      pairing (toReal (F.ray (F.coneRays σ j))) z
        ≤ pairing (toReal (F.ray (F.coneRays σ j))) (c σ))
    (w : Fin 3 → ℝ) :
    ∃ σ : F.ConeIdx, pairing w z ≤ pairing w (c σ) := by
  rcases F.complete w with ⟨σ, a, ha, hw⟩
  refine ⟨σ, ?_⟩
  rw [hw, pairing_sum_left, pairing_sum_left]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [pairing_smul_left, pairing_smul_left]
  exact mul_le_mul_of_nonneg_left (hcone σ j) (ha j)

/-- Completeness and Hahn–Banach separation imply `z ∈ convexHull ℝ (Set.range c)`. -/
lemma mem_convexHull_of_cone_ineq {F : SmoothFan} (c : F.ConeIdx → (Fin 3 → ℝ))
    (z : Fin 3 → ℝ)
    (hcone : ∀ σ (j : Fin 3),
      pairing (toReal (F.ray (F.coneRays σ j))) z
        ≤ pairing (toReal (F.ray (F.coneRays σ j))) (c σ)) :
    z ∈ convexHull ℝ (Set.range c) := by
  by_contra hz
  have hcomp : IsCompact (convexHull ℝ (Set.range c)) :=
    (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
  have hclosed : IsClosed (convexHull ℝ (Set.range c)) := hcomp.isClosed
  have hconv : Convex ℝ (convexHull ℝ (Set.range c)) := convex_convexHull ℝ _
  obtain ⟨f, u, hfu, hfz⟩ := geometric_hahn_banach_closed_point hconv hclosed hz
  let w : Fin 3 → ℝ := fun k => f (Pi.single k 1)
  have hf_eq : ∀ x : Fin 3 → ℝ, f x = pairing w x := by
    intro x
    have hx : x = ∑ k : Fin 3, x k • Pi.single k (1 : ℝ) := by
      ext j; simp [Pi.single_apply]
    conv_lhs => rw [hx]
    rw [map_sum]
    simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
  obtain ⟨σ, hσ⟩ := exists_cone_pairing_le c z hcone w
  have hcσ : f (c σ) < u := hfu (c σ) (subset_convexHull ℝ _ ⟨σ, rfl⟩)
  rw [hf_eq] at hcσ hfz
  linarith

/-- A smooth polytope `P` equals the convex hull of its vertices `p_σ`. -/
lemma SmoothPolytope.toSet_eq_convexHull_vertices {F : SmoothFan} (P : SmoothPolytope F) :
    P.toSet = convexHull ℝ (Set.range (fun σ : F.ConeIdx => toReal (P.vertex σ))) := by
  apply Set.Subset.antisymm
  · intro x hx
    refine mem_convexHull_of_cone_ineq (fun σ => toReal (P.vertex σ)) x fun σ j => ?_
    rw [pairing_toReal, P.vertex_tight σ j]
    exact hx (F.coneRays σ j)
  · refine convexHull_min ?_ P.convex_toSet
    rintro _ ⟨σ, rfl⟩
    exact P.vertex_mem σ

/-- Every smooth polytope `P.toSet` is compact. -/
lemma SmoothPolytope.isCompact_toSet {F : SmoothFan} (P : SmoothPolytope F) :
    IsCompact P.toSet := by
  rw [P.toSet_eq_convexHull_vertices]
  exact (Set.finite_range _).isCompact_convexHull (𝕜 := ℝ)

/-- Every point `z ∈ (P.add Q).toSet` has a nonempty real decomposition fiber `K_z = P ∩ (z - Q)`. -/
lemma fiber_nonempty_of_mem_add {F : SmoothFan} (P Q : SmoothPolytope F)
    {z : Fin 3 → ℝ} (hz : z ∈ (P.add Q).toSet) :
    (fiber P Q z).Nonempty := by
  rw [(P.add Q).toSet_eq_convexHull_vertices] at hz
  obtain ⟨lam, hlam0, hlam1, hz_eq⟩ :=
    mem_convexHull_range_iff_exists_weights (fun σ => toReal ((P.add Q).vertex σ)) hz
  refine ⟨∑ σ : F.ConeIdx, lam σ • toReal (P.vertex σ), ?_, ?_⟩
  · exact P.convex_toSet.sum_mem (fun σ _ => hlam0 σ) hlam1 (fun σ _ => P.vertex_mem σ)
  · have hsub : z - ∑ σ : F.ConeIdx, lam σ • toReal (P.vertex σ)
        = ∑ σ : F.ConeIdx, lam σ • toReal (Q.vertex σ) := by
      rw [← hz_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← smul_sub]
      congr 1
      change toReal (P.vertex σ + Q.vertex σ) - toReal (P.vertex σ) = toReal (Q.vertex σ)
      rw [toReal_add]
      abel
    rw [hsub]
    exact Q.convex_toSet.sum_mem (fun σ _ => hlam0 σ) hlam1 (fun σ _ => Q.vertex_mem σ)

/-- Local criterion (Section 1 of R160):
    If both `P` and `Q` contain translates of `B_σ` at corresponding vertices `p_σ, q_σ`,
    and `-u(D_σ) ≤ d_u(z)` on the three rays of each maximal cone `σ`, then there exist
    convex weights `λ_σ ≥ 0`, `∑ λ_σ = 1` such that `∑ λ_σ (p_σ + B_σ) ⊆ K_z`. -/
theorem local_criterion_box_average_subset {F : SmoothFan}
    (P Q : SmoothPolytope F) (z : Fin 3 → ℝ)
    (v : F.ConeIdx → Fin 3 → Fin 3 → ℤ)
    (hPbox : ∀ σ, ∀ b ∈ latticeBox (v σ), toReal (P.vertex σ) + b ∈ P.toSet)
    (hQbox : ∀ σ, ∀ b ∈ latticeBox (v σ), toReal (Q.vertex σ) + b ∈ Q.toSet)
    (hdepth : ∀ σ (j : Fin 3),
      -pairing (toReal (F.ray (F.coneRays σ j))) (toReal (boxDiag (v σ)))
        ≤ slack P Q (F.coneRays σ j) z) :
    ∃ lam : F.ConeIdx → ℝ,
      (∀ σ, 0 ≤ lam σ) ∧ (∑ σ : F.ConeIdx, lam σ = 1) ∧
      ∀ b : F.ConeIdx → (Fin 3 → ℝ), (∀ σ, b σ ∈ latticeBox (v σ)) →
        (∑ σ : F.ConeIdx, lam σ • (toReal (P.vertex σ) + b σ)) ∈ fiber P Q z := by
  let c : F.ConeIdx → (Fin 3 → ℝ) := fun σ =>
    toReal (P.vertex σ) + toReal (Q.vertex σ) + toReal (boxDiag (v σ))
  have hcone : ∀ σ (j : Fin 3),
      pairing (toReal (F.ray (F.coneRays σ j))) z
        ≤ pairing (toReal (F.ray (F.coneRays σ j))) (c σ) := by
    intro σ j
    have hd := hdepth σ j
    simp only [c, slack] at hd ⊢
    rw [pairing_add_right, pairing_add_right, pairing_toReal, pairing_toReal,
        P.vertex_tight σ j, Q.vertex_tight σ j]
    linarith
  have hz_hull : z ∈ convexHull ℝ (Set.range c) := mem_convexHull_of_cone_ineq c z hcone
  obtain ⟨lam, hlam_nonneg, hlam_sum, hz_eq⟩ := mem_convexHull_range_iff_exists_weights c hz_hull
  refine ⟨lam, hlam_nonneg, hlam_sum, fun b hb => ⟨?_, ?_⟩⟩
  · -- Membership in `P.toSet` by convexity
    have hPconv := P.convex_toSet
    exact hPconv.sum_mem (fun σ _ => hlam_nonneg σ) hlam_sum
      (fun σ _ => hPbox σ (b σ) (hb σ))
  · -- Membership of `z - ∑ λ_σ (p_σ + b_σ)` in `Q.toSet` using `D_σ - b_σ ∈ B_σ`
    have hsub_eq :
        z - ∑ σ : F.ConeIdx, lam σ • (toReal (P.vertex σ) + b σ)
          = ∑ σ : F.ConeIdx, lam σ • (toReal (Q.vertex σ) + (toReal (boxDiag (v σ)) - b σ)) := by
      rw [← hz_eq, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun σ _ => ?_
      rw [← smul_sub]
      congr 1
      simp only [c]
      abel
    rw [hsub_eq]
    have hQconv := Q.convex_toSet
    exact hQconv.sum_mem (fun σ _ => hlam_nonneg σ) hlam_sum
      (fun σ _ => hQbox σ (toReal (boxDiag (v σ)) - b σ) (latticeBox_compl (v σ) (hb σ)))

end OdaSelf
