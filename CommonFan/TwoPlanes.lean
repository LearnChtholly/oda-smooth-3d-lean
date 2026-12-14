import CommonFan.LinkFan
import CommonFan.Shear

noncomputable section
namespace CommonFan
variable {F : SmoothFan} {L : SmoothPolytope F}

/-- Every vertex is on the given facet or on a single strictly higher plane. -/
def TwoPlanes (L : SmoothPolytope F) (r : F.RayIdx) : Prop :=
  ∃ H : ℤ, 0 < H ∧ ∀ s, D L r (L.vertex s) = 0 ∨ D L r (L.vertex s) = H

private lemma top_gap (M : SmoothPolytope F) (r : F.RayIdx) (s : F.ConeIdx) (p : Z) :
    D M r (M.vertex s) - D M r p =
    ∑ j, D M (F.coneRays s j) p * E F r (F.edgeStep s j) := by
  have h := F.expand_in_edgeBasis s (p - M.vertex s)
  rw [Fin.sum_univ_three] at h ⊢
  have he := congrArg (intPairing (F.ray r)) h
  simp only [intPairing_add_right,intPairing_smul_right,intPairing_sub_right,
    M.vertex_tight,neg_sub] at he
  unfold D E; linarith only [he]

private lemma below_end (M : SmoothPolytope F) (s : F.ConeIdx) (j : Fin 3)
    (x : ℤ) (hx : 0 ≤ x) (hl : x < M.edgeLength s j)
    (u : F.RayIdx) (hu : ∀ k, F.coneRays s k ≠ u) :
    intPairing (F.ray u) (M.vertex s + x • F.edgeStep s j) < M.h u := by
  have ha := M.vertex_strict s u hu
  have hb := M.vertex_le (F.adj s j) u
  rw [M.vertex_adj_eq,intPairing_add_right,intPairing_smul_right] at hb
  rw [intPairing_add_right,intPairing_smul_right]
  nlinarith

/-- Lemma 5. Boundary targets are handled first. In the segment and point
    cases an interior target is at least two units below the top, so we can
    choose both heights strictly below the ends, avoiding singular sections. -/
theorem two_planes_split (P Q L : SmoothPolytope F) (r : F.RayIdx)
    (htwo : TwoPlanes L r) (z : Z) (hz : InP (P.add Q) z) : Split P Q z := by
  by_cases hb : ∃ i, D (P.add Q) i z = 0
  · obtain ⟨i,h⟩ := hb
    exact depth_zero_split P Q i z hz h
  push Not at hb
  have hpos (i) : 1 ≤ D (P.add Q) i z := by have := hz i; have := hb i; omega
  obtain ⟨H,hH,hplanes⟩ := htwo
  obtain ⟨s₀,j₀,h₀⟩ := F.ray_in_cone r
  let s := F.adj s₀ j₀
  have endH (t : F.ConeIdx) (j) (hj : F.coneRays t j = r) :
      D L r (L.vertex (F.adj t j)) = H := by
    have he : 1 ≤ D L r (L.vertex (F.adj t j)) := by rw [← hj]; exact L.edgeLength_pos _ _
    exact (hplanes _).resolve_left (by omega)
  have hs : D L r (L.vertex s) = H := endH _ _ h₀
  let c (j : Fin 3) := E F r (F.edgeStep s j)
  have hc (j) : 0 ≤ c j := by
    have ha : D L r (L.vertex (F.adj s j)) ≤ H := by rcases hplanes (F.adj s j) with h|h <;> omega
    rw [L.vertex_adj_eq,D_add,E_mul,hs] at ha
    unfold c; nlinarith [L.edgeLength_pos s j]
  let height (M : SmoothPolytope F) := D M r (M.vertex s)
  have lengths (M : SmoothPolytope F) (t : F.ConeIdx) (j) (hj : F.coneRays t j = r) :
      M.edgeLength t j = height M := by
    let a := F.adj t j
    have hsum := top_gap L r s (L.vertex a)
    rw [hs,show D L r (L.vertex a) = H from endH t j hj,sub_self] at hsum
    have hall := (Finset.sum_eq_zero_iff_of_nonneg
      (s := Finset.univ) (f := fun k => D L (F.coneRays s k) (L.vertex a) * c k)
      (fun k _ => mul_nonneg (InP.vert L a _) (hc k))).mp hsum.symm
    have hg := top_gap M r s (M.vertex a)
    have hz' : D M r (M.vertex s) - D M r (M.vertex a) = 0 := by
      rw [hg]
      refine Finset.sum_eq_zero fun k hk => ?_
      rcases mul_eq_zero.mp (hall k hk) with h|h
      · rw [transfer h M,zero_mul]
      · exact mul_eq_zero_of_right _ h
    unfold SmoothPolytope.edgeLength
    rw [hj]; exact (sub_eq_zero.mp hz').symm
  have ht (M : SmoothPolytope F) : 1 ≤ height M :=
    (M.edgeLength_pos s₀ j₀).trans_eq (lengths M _ _ h₀)
  have gap := top_gap (P.add Q) r s z
  have hadd : D (P.add Q) r ((P.add Q).vertex s) = height P + height Q := by
    simp only [height,D,SmoothPolytope.add,intPairing_add_right]; ring
  rw [hadd] at gap
  by_cases hdeep : 2 ≤ ∑ j, c j
  · have hg : 2 ≤ height P + height Q - D (P.add Q) r z := by
      rw [gap]
      exact hdeep.trans (Finset.sum_le_sum fun k _ => le_mul_of_one_le_left (hc k) (hpos _))
    let X := D (P.add Q) r z
    let x := min X (height P - 1)
    have hp := ht P
    have hq := ht Q
    have hX : 0 ≤ X := hz _
    change 2 ≤ height P + height Q - X at hg
    have ha : 0 ≤ x := by unfold x; omega
    have hd : 0 ≤ X-x := by unfold x; omega
    have ha' (t j) (h : F.coneRays t j = r) : x < P.edgeLength t j := by
      rw [lengths P t j h]; unfold x; omega
    have hd' (t j) (h : F.coneRays t j = r) : X-x < Q.edgeLength t j := by
      rw [lengths Q t j h]; unfold x; omega
    exact smooth_slab_split P Q r z hz x (X-x) ha hd
      (fun t j h => (ha' t j h).le) (fun t j h => (hd' t j h).le)
      (fun t j h u hu _ => below_end _ _ _ _ ha (ha' t j h) u hu)
      (fun t j h u hu _ => below_end _ _ _ _ hd (hd' t j h) u hu)
      (by change X = _; omega)
  -- A single positive coefficient means the top is the opposite facet.
  have hex : ∃ j, 1 ≤ c j := by
    by_contra! hn
    have hzero (j) : E F r (F.edgeStep s j) = 0 := by
      change c j = 0; have := hc j; have := hn j; omega
    have h := top_gap L r s (L.vertex s₀)
    rw [hs,← h₀,D_tight,h₀] at h
    simp [hzero] at h
    omega
  obtain ⟨j,hj⟩ := hex
  let u := F.coneRays s j
  have hc' (k) : c k = if k = j then 1 else 0 := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j)] at hdeep
    have he : 0 ≤ ∑ i ∈ Finset.univ.erase j, c i := Finset.sum_nonneg fun i _ => hc i
    split_ifs with hk
    · subst k; omega
    have hle := Finset.single_le_sum (s := Finset.univ.erase j) (f := c) (fun i _ => hc i)
      (Finset.mem_erase.mpr ⟨hk,Finset.mem_univ k⟩)
    have := hc k; omega
  have eq (p : Z) : D L r p + D L u p = H := by
    have h := top_gap L r s p
    change D L r (L.vertex s) - D L r p = ∑ k, D L (F.coneRays s k) p * c k at h
    rw [hs] at h
    simp [hc'] at h
    unfold u; linarith
  have hopp : F.ray u = -F.ray r := by
    ext k
    have he := eq (Pi.single k 1)
    have he0 := eq 0
    simp [D,intPairing,Pi.single_apply] at he he0
    simp only [Pi.neg_apply]; linarith
  apply parallel_ends_split P Q r u hopp _ z hz
  intro t
  rcases hplanes t with h|h
  · left; by_contra! hh
    exact (sub_pos.mpr (L.vertex_strict t r hh)).ne' h
  · right; by_contra! hh
    exact (sub_pos.mpr (L.vertex_strict t u hh)).ne' (by change D L u (L.vertex t) = 0; linarith only [h,eq (L.vertex t)])

lemma twoPlanes_of_thin (r : F.RayIdx) (hn : ¬ Reaches L r) : TwoPlanes L r := by
  refine ⟨1,by decide,fun s => ?_⟩
  have h : ¬2 ≤ D L r (L.vertex s) := fun h => hn ⟨s,h⟩
  have := InP.vert L s r; omega

end CommonFan
