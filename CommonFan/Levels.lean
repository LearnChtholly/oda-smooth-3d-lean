import CommonFan.Triangle
noncomputable section
namespace CommonFan
variable {F : SmoothFan} {L : SmoothPolytope F} {i j : F.RayIdx}

/-- A linear bound supported at a vertex can be tested on the first edge steps. -/
lemma tangent (s : F.ConeIdx) (n : ℤ)
    (hs : ∀ m, 0 ≤ E F j (F.edgeStep s m) + n * E F i (F.edgeStep s m))
    {p : Z} (hp : InP L p) :
    D L j p + n * D L i p ≤ D L j (L.vertex s) + n * D L i (L.vertex s) := by
  have h := F.expand_in_edgeBasis s (p - L.vertex s)
  rw [Fin.sum_univ_three] at h
  have hsum (r : F.RayIdx) : D L r (L.vertex s) - D L r p =
      D L (F.coneRays s 0) p * E F r (F.edgeStep s 0) +
      D L (F.coneRays s 1) p * E F r (F.edgeStep s 1) +
      D L (F.coneRays s 2) p * E F r (F.edgeStep s 2) := by
    have hx := congrArg (intPairing (F.ray r)) h
    simp only [intPairing_add_right,intPairing_smul_right,intPairing_sub_right,
      L.vertex_tight,neg_sub] at hx
    unfold D E; linarith only [hx]
  have hn (m) := mul_nonneg (hp (F.coneRays s m)) (hs m)
  linarith only [hsum j,congrArg (n * ·) (hsum i),hn 0,hn 1,hn 2]

/-- The height-one bound at integral points controls the entire polytope.
    Choose a vertex maximizing the second coordinate on the base. -/
lemma pair_le_two (base : ∃ v, D L i (L.vertex v) = 0 ∧ 1 ≤ D L j (L.vertex v))
    (hi : Reaches L i) (hj : Reaches L j)
    (one : ∀ p, InP L p → D L i p = 1 → D L j p ≤ 1) :
    ∀ p, InP L p → D L i p + D L j p ≤ 2 := by
  classical
  let B := Finset.univ.filter fun s => D L i (L.vertex s) = 0
  have hB : B.Nonempty := by
    obtain ⟨s,m,rfl⟩ := F.ray_in_cone i
    exact ⟨s,Finset.mem_filter.mpr ⟨Finset.mem_univ _,D_tight _ _ _⟩⟩
  obtain ⟨s,hs,hmax⟩ := Finset.exists_max_image B (fun s => D L j (L.vertex s)) hB
  have h0 := (Finset.mem_filter.mp hs).2
  change D L i (L.vertex s) = 0 at h0
  have ht : ∃ l, F.coneRays s l = i := by
    by_contra hn
    push Not at hn
    exact (sub_pos.mpr (L.vertex_strict _ _ hn)).ne' h0
  obtain ⟨l,rfl⟩ := ht
  let A := D L j (L.vertex s)
  have bound (p : Z) (hp : InP L p) :
      D L j p + (A-1)*D L (F.coneRays s l) p ≤ A := by
    have he (m) : 0 ≤ E F j (F.edgeStep s m) + (A-1)*E F (F.coneRays s l) (F.edgeStep s m) := by
      have hm : E F (F.coneRays s l) (F.edgeStep s m) = if l = m then -1 else 0 :=
        F.intPairing_coneRay_edgeStep _ _ _
      by_cases hl : l = m
      · rw [hm,ite_eq_left hl]
        have hx := one _ (InP.step L s m) (by rw [D_add,h0,hm,ite_eq_left hl]; decide)
        rw [D_add] at hx
        unfold A; linarith
      · rw [ite_eq_right hl] at hm
        have hy : F.adj s m ∈ B := Finset.mem_filter.mpr ⟨Finset.mem_univ _,by
          rw [L.vertex_adj_eq,D_add,E_mul,h0,hm]; ring⟩
        have hx := hmax _ hy
        rw [L.vertex_adj_eq,D_add,E_mul] at hx
        rw [hm]
        nlinarith [L.edgeLength_pos s m]
    have hh := tangent s (A-1) he hp
    rw [h0,mul_zero,add_zero] at hh
    exact hh
  obtain ⟨t,ht⟩ := hj
  change 2 ≤ D L j (L.vertex t) at ht
  have hA : 2 ≤ A := by
    obtain ⟨v,hv,hv'⟩ := base
    have ha : 1 ≤ A := hv'.trans (hmax _ (Finset.mem_filter.mpr ⟨Finset.mem_univ _,hv⟩))
    have hx := bound _ (InP.vert L t)
    nlinarith [InP.vert L t (F.coneRays s l)]
  obtain ⟨v,hv⟩ := hi
  change 2 ≤ D L (F.coneRays s l) (L.vertex v) at hv
  have hv' := bound _ (InP.vert L v)
  have heq : A = 2 := by nlinarith [InP.vert L v j]
  intro p hp
  have := bound p hp
  rw [heq] at this; linarith

end CommonFan
