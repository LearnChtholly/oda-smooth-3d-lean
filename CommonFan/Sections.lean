import CommonFan.LocalCriterion

noncomputable section
open scoped Pointwise
namespace CommonFan
namespace Sections

variable {F : SmoothFan}
abbrev V := Fin 3 → ℝ

/-- Vertices with their distinguished edge leaving the chosen facet. -/
abbrev Label (F : SmoothFan) (r : F.RayIdx) :=
  {p : F.ConeIdx × Fin 3 // F.coneRays p.1 p.2 = r}

def slice (L : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) : Set V :=
  {x ∈ L.toSet | pairing (toReal (F.ray r)) x = (L.h r : ℝ) - s}

def point (L : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) (p : Label F r) : V :=
  toReal (L.vertex p.val.1) + s • toReal (F.edgeStep p.val.1 p.val.2)

/-- 0 ≤ s ≤ the minimum length of the edges leaving the facet. -/
def Fits (L : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ p : Label F r, s ≤ (L.edgeLength p.val.1 p.val.2 : ℝ)

variable {P Q L : SmoothPolytope F} {r : F.RayIdx} {s t : ℝ}

lemma slice_convex (L : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) : Convex ℝ (slice L r s) := by
  rintro x ⟨hx,hx'⟩ y ⟨hy,hy'⟩ a b ha hb hab
  refine ⟨L.convex_toSet hx hy ha hb hab,?_⟩
  rw [pairing_add_right,pairing_smul_right,pairing_smul_right,hx',hy',← add_mul,hab,one_mul]

lemma incident (L : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) (p : Label F r) (l : Fin 3) :
    pairing (toReal (F.ray (F.coneRays p.val.1 l))) (point L r s p) =
      (L.h (F.coneRays p.val.1 l) : ℝ) - if l = p.val.2 then s else 0 := by
  rw [point,pairing_add_right,pairing_smul_right,pairing_toReal,pairing_toReal,
    L.vertex_tight,F.intPairing_coneRay_edgeStep]
  split_ifs <;> push_cast <;> ring

lemma point_mem (h : Fits L r s) (p : Label F r) : point L r s p ∈ slice L r s := by
  constructor
  · intro i
    have ha := L.vertex_mem p.val.1 i
    have hb := L.vertex_mem (F.adj p.val.1 p.val.2) i
    rw [L.vertex_adj_eq,toReal_add,toReal_smul,pairing_add_right,pairing_smul_right] at hb
    rw [point,pairing_add_right,pairing_smul_right]
    rcases le_total 0 (pairing (toReal (F.ray i)) (toReal (F.edgeStep p.val.1 p.val.2))) with hl|hl
    · linarith only [hb,mul_le_mul_of_nonneg_right (h.2 p) hl]
    · linarith only [ha,mul_nonpos_of_nonneg_of_nonpos h.1 hl]
  · have hh := incident L r s p p.val.2
    rw [p.property,ite_eq_left rfl] at hh; exact hh

/-- The normal cones on the base jointly support the entire slice, including
    its endpoint where two section vertices can coincide. -/
lemma support (P : SmoothPolytope F) (i0 : F.RayIdx) (s : ℝ) {x : V} (hx : x ∈ slice P i0 s)
    (w_lift : V) : ∃ p : Label F i0, pairing w_lift x ≤ pairing w_lift (point P i0 s p) := by
  obtain ⟨σ0,j0,hσ0⟩ := F.ray_in_cone i0
  let M : ℝ := 1 + ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|
  have hM_pos : 0 < M := by
    have hsum : 0 ≤ ∑ ρ : F.ConeIdx, |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))| :=
      Finset.sum_nonneg fun _ _ => abs_nonneg _
    dsimp [M]; linarith
  let W : Fin 3 → ℝ := M • toReal (F.ray i0) + w_lift
  obtain ⟨σ, c, hc_nonneg, hW_eq⟩ := F.complete W
  have hσ_has_i0 : ∃ j : Fin 3, F.coneRays σ j = i0 := by
    by_contra hnot; push Not at hnot
    have hd_pos : 1 ≤ P.h i0 - intPairing (F.ray i0) (P.vertex σ) := by
      have := P.vertex_strict σ i0 hnot; omega
    have hle0 : pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) ≤ 0 := by
      rw [hW_eq, pairing_sum_left]
      refine Finset.sum_nonpos fun j _ => ?_
      rw [pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal, P.vertex_tight σ j]
      have hle : (intPairing (F.ray (F.coneRays σ j)) (P.vertex σ0) : ℝ) ≤ (P.h (F.coneRays σ j) : ℝ) := by
        exact_mod_cast P.vertex_le σ0 (F.coneRays σ j)
      exact mul_nonpos_of_nonneg_of_nonpos (hc_nonneg j) (by linarith)
    have hgt0 : 0 < pairing W (toReal (P.vertex σ0) - toReal (P.vertex σ)) := by
      dsimp [W]
      rw [pairing_add_left, pairing_smul_left, pairing_sub_right, pairing_toReal, pairing_toReal,
          ← hσ0, P.vertex_tight σ0 j0, hσ0]
      have hd_r : (1 : ℝ) ≤ (P.h i0 : ℝ) - (intPairing (F.ray i0) (P.vertex σ) : ℝ) := by
        exact_mod_cast hd_pos
      have habs_le : |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex σ))| ≤ M - 1 := by
        have hle_sum := Finset.single_le_sum
          (f := fun ρ : F.ConeIdx => |pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex ρ))|)
          (fun _ _ => abs_nonneg _) (Finset.mem_univ σ)
        dsimp [M]; linarith
      have hneg_le := neg_abs_le (pairing w_lift (toReal (P.vertex σ0) - toReal (P.vertex σ)))
      nlinarith
    linarith
  obtain ⟨j,hj⟩ := hσ_has_i0
  let p : Label F i0 := ⟨(σ,j),hj⟩
  have hh : pairing W x ≤ pairing W (point P i0 s p) := by
    rw [hW_eq,pairing_sum_left,pairing_sum_left]
    refine Finset.sum_le_sum fun l _ => ?_
    rw [pairing_smul_left,pairing_smul_left]
    apply mul_le_mul_of_nonneg_left _ (hc_nonneg l)
    have he := incident P i0 s p l
    change pairing (toReal (F.ray (F.coneRays σ l))) (point P i0 s p) =
      (P.h (F.coneRays σ l) : ℝ) - if l = j then s else 0 at he
    rw [he]
    split_ifs with hl
    · rw [hl,hj,hx.2]
    · rw [sub_zero]; exact hx.1 _
  have he := incident P i0 s p j
  change pairing (toReal (F.ray (F.coneRays σ j))) (point P i0 s p) =
      (P.h (F.coneRays σ j) : ℝ) - if j = j then s else 0 at he
  rw [hj,ite_eq_left rfl] at he
  dsimp only [W] at hh
  rw [pairing_add_left,pairing_add_left,pairing_smul_left,pairing_smul_left,hx.2,he] at hh
  exact ⟨p,by linarith⟩

/-- Lemma 4, equation (2), for every real height in the initial slab. -/
theorem slice_hull (h : Fits L r s) :
    slice L r s = convexHull ℝ (Set.range (point L r s)) := by
  classical
  refine Set.Subset.antisymm ?_ (convexHull_min ?_ (slice_convex L r s))
  · intro z hz
    let c := point L r s
    by_contra hnot
    have hcomp := (Set.finite_range c).isCompact_convexHull (𝕜 := ℝ)
    obtain ⟨f,u,hfu,hfz⟩ := geometric_hahn_banach_closed_point
      (convex_convexHull ℝ (Set.range c)) hcomp.isClosed hnot
    let w : Fin 3 → ℝ := fun k => f (Pi.single k 1)
    have hf_eq : ∀ x : Fin 3 → ℝ, f x = pairing w x := by
      intro x
      have hx : x = ∑ k : Fin 3, x k • Pi.single k (1 : ℝ) := by
        ext j; simp [Pi.single_apply]
      conv_lhs => rw [hx]
      rw [map_sum]
      simp [pairing, w, map_smul, smul_eq_mul, mul_comm]
    obtain ⟨p,hp⟩ := support L r s hz w
    have hc := hfu (c p) (subset_convexHull ℝ _ ⟨p,rfl⟩)
    rw [hf_eq] at hc hfz
    exact (not_lt_of_ge hp) (lt_trans hc hfz)
  · rintro _ ⟨p,rfl⟩
    exact point_mem h p

/-- Lemma 4, equation (3). -/
theorem slice_add (hp : Fits P r s) (hq : Fits Q r t) :
    slice (P.add Q) r (s+t) = slice P r s + slice Q r t := by
  have hh : Fits (P.add Q) r (s+t) := by
    refine ⟨add_nonneg hp.1 hq.1,fun p => ?_⟩
    have he : (P.add Q).edgeLength p.val.1 p.val.2 =
        P.edgeLength p.val.1 p.val.2 + Q.edgeLength p.val.1 p.val.2 := by
      simp only [SmoothPolytope.edgeLength,SmoothPolytope.add,intPairing_add_right]; ring
    rw [he,Int.cast_add]; exact add_le_add (hp.2 p) (hq.2 p)
  apply Set.Subset.antisymm
  · rw [slice_hull hh]
    apply convexHull_min _ ((slice_convex P r s).add (slice_convex Q r t))
    rintro _ ⟨p,rfl⟩
    exact ⟨_,point_mem hp p,_,point_mem hq p,by
      simp only [point,SmoothPolytope.add,toReal_add,add_smul]; abel⟩
  · rintro _ ⟨x,⟨hx,hx'⟩,y,⟨hy,hy'⟩,rfl⟩
    constructor
    · intro i
      rw [pairing_add_right]
      simp only [SmoothPolytope.add,Int.cast_add]
      exact add_le_add (hx i) (hy i)
    · rw [pairing_add_right,hx',hy']
      simp only [SmoothPolytope.add,Int.cast_add]; ring

end Sections
end CommonFan
