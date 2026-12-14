import CommonFan.Sections

noncomputable section
namespace CommonFan.Sections
variable {F : SmoothFan} {P Q : SmoothPolytope F} {r : F.RayIdx} {s t : ℝ}

/-- At an integer height the finite hull in (2) is a lattice hull. -/
theorem integer_slice {k : ℤ} (h : Fits P r k) :
    ∃ a : Label F r → Fin 3 → ℤ,
      slice P r k = convexHull ℝ (Set.range (fun p => toReal (a p))) := by
  refine ⟨fun p => P.vertex p.val.1 + k • F.edgeStep p.val.1 p.val.2,?_⟩
  rw [slice_hull h]
  simp only [toReal_add,toReal_smul]
  rfl

/-- Normal cone lifted from the common hyperplane direction to the ambient dual.
    This convention handles sections that lose dimension at the endpoint. -/
def normal (P : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) (p : Label F r) : Set V :=
  {u | ∀ x ∈ slice P r s, pairing u x ≤ pairing u (point P r s p)}

def BeforeEnd (P : SmoothPolytope F) (r : F.RayIdx) (s : ℝ) : Prop :=
  0 ≤ s ∧ ∀ p : Label F r, s < (P.edgeLength p.val.1 p.val.2 : ℝ)

lemma BeforeEnd.fits (h : BeforeEnd P r s) : Fits P r s := ⟨h.1,fun p => (h.2 p).le⟩

private lemma strict (h : BeforeEnd P r s) (p : Label F r) (i : F.RayIdx)
    (hi : ∀ l, F.coneRays p.val.1 l ≠ i) :
    pairing (toReal (F.ray i)) (point P r s p) < P.h i := by
  have ha : pairing (toReal (F.ray i)) (toReal (P.vertex p.val.1)) < P.h i := by
    rw [pairing_toReal]; exact_mod_cast P.vertex_strict _ _ hi
  have hb := P.vertex_mem (F.adj p.val.1 p.val.2) i
  rw [P.vertex_adj_eq,toReal_add,toReal_smul,pairing_add_right,pairing_smul_right] at hb
  rw [point,pairing_add_right,pairing_smul_right]
  rcases lt_or_ge 0 (pairing (toReal (F.ray i)) (toReal (F.edgeStep p.val.1 p.val.2))) with hl|hl
  · linarith only [hb,mul_lt_mul_of_pos_right (h.2 p) hl]
  · linarith only [ha,mul_nonpos_of_nonneg_of_nonpos h.1 hl]

/-- A positive multiple of a displacement at the target label is possible
    at the source label. Nonincident inequalities have strictly positive slack. -/
private lemma small_step (hp : BeforeEnd P r s) (p : Label F r)
    {x : V} (hx : x ∈ slice Q r t) :
    ∃ ε : ℝ, 0 < ε ∧ point P r s p + ε • (x - point Q r t p) ∈ slice P r s := by
  classical
  let gap (i : F.RayIdx) := (P.h i : ℝ) - pairing (toReal (F.ray i)) (point P r s p)
  let rate (i : F.RayIdx) := pairing (toReal (F.ray i)) (x - point Q r t p)
  have hgap (i) : 0 ≤ gap i := sub_nonneg.mpr ((point_mem hp.fits p).1 i)
  have pos (i) (hi : 0 < rate i) : 0 < gap i := by
    apply sub_pos.mpr
    apply strict hp p i
    intro l hl
    subst i
    unfold rate at hi
    rw [pairing_sub_right,incident] at hi
    split_ifs at hi with h
    · rw [h,p.property,hx.2] at hi; linarith
    · linarith only [hi,hx.1 (F.coneRays p.val.1 l)]
  let bound (i) := if 0 < rate i then gap i / rate i else 1
  obtain ⟨i,_,hmin⟩ := Finset.univ.exists_min_image bound ⟨r,Finset.mem_univ _⟩
  have he : 0 < bound i := by
    dsimp [bound]; split_ifs with h
    · exact div_pos (pos i h) h
    · exact zero_lt_one
  refine ⟨bound i,he,?_,?_⟩
  · intro j
    rw [pairing_add_right,pairing_smul_right]
    apply le_sub_iff_add_le'.mp
    change bound i * rate j ≤ gap j
    by_cases h : 0 < rate j
    · apply (le_div_iff₀ h).mp
      simpa only [bound,ite_eq_left h] using hmin j (Finset.mem_univ _)
    · exact (mul_nonpos_of_nonneg_of_nonpos he.le (le_of_not_gt h)).trans (hgap j)
  · have hQ := incident Q r t p p.val.2
    rw [p.property,ite_eq_left rfl] at hQ
    rw [pairing_add_right,pairing_smul_right,pairing_sub_right,(point_mem hp.fits p).2,hx.2,hQ]
    ring

/-- Lemma 4. Each old cone is contained in the corresponding endpoint cone. -/
theorem normal_subset (hp : BeforeEnd P r s) (_hq : Fits Q r t) (p : Label F r) :
    normal P r s p ⊆ normal Q r t p := by
  intro u hu x hx
  obtain ⟨ε,he,hmem⟩ := small_step hp p hx
  have h := hu _ hmem
  rw [pairing_add_right,pairing_smul_right,pairing_sub_right] at h
  by_contra! hh
  linarith only [h,mul_pos he (sub_pos.mpr hh)]

theorem normal_eq (hp : BeforeEnd P r s) (hq : BeforeEnd Q r t) (p : Label F r) :
    normal P r s p = normal Q r t p :=
  Set.Subset.antisymm (normal_subset hp hq.fits p) (normal_subset hq hp.fits p)

end CommonFan.Sections
