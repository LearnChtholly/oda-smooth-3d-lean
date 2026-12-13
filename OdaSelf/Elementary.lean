import OdaSelf.Triangle
noncomputable section
namespace OdaSelf.Chart
variable {F : SmoothFan} {C : Chart F} {L P Q : SmoothPolytope F} {z : Z}
  {w u : F.RayIdx} {i j : Fin 3}

lemma affine_nonneg {a b x H : ℤ} (hx : 0 ≤ x) (hx' : x ≤ H)
    (ha : 0 ≤ a) (hb : 0 ≤ a + H*b) : 0 ≤ a + x*b := by
  rcases le_total 0 b with h|h
  · exact add_nonneg ha (mul_nonneg hx h)
  · exact hb.trans (add_le_add_right (mul_le_mul_of_nonpos_right hx' h) _)

lemma Triangle.ends (h : C.Triangle w)
    (ends : ∀ L : SmoothPolytope F,
      InP L (C.pt L (C.H L) (C.A L + C.H L*C.slope w) 0) ∧
      InP L (C.pt L (C.H L) 0 (C.A L + C.H L*C.slope w)))
    (height : ∀ (L : SmoothPolytope F) (p : Z), InP L p → D L (C.r C.k) p ≤ C.H L)
    (hz : InP (P.add Q) z) : Split P Q z := by
  refine h.parallel ?_ height hz
  intro L x hx hx' y t hy ht hs
  refine C.section_mem L (C.axis L hx hx') ?_ ?_ hy ht hs
  · intro r
    have h0 := h.base L (y := C.A L) (t := 0) (by linarith [C.Apos L]) le_rfl (by omega) r
    have h1 := (ends L).1 r
    simp only [row,zero_mul,sub_zero] at h0 h1 ⊢
    have hh := affine_nonneg (b := -E F r (C.e C.k) - C.slope w * E F r (C.e C.a))
      hx hx' h0 (by linarith only [h1])
    linarith only [hh]
  · intro r
    have h0 := h.base L (y := 0) (t := C.A L) le_rfl (by linarith [C.Apos L]) (by omega) r
    have h1 := (ends L).2 r
    simp only [row,zero_mul,sub_zero] at h0 h1 ⊢
    have hh := affine_nonneg (b := -E F r (C.e C.k) - C.slope w * E F r (C.e C.b))
      hx hx' h0 (by linarith only [h1])
    linarith only [hh]

lemma simplex (h : C.Triangle w) (g : C.Wall C.k w) (hz : InP (P.add Q) z) :
    Split P Q z := by
  have he : ∀ L, C.A L = C.H L := fun L => (h.left.size L).symm.trans (g.size L)
  have hb : C.slope w = -1 := congrArg Neg.neg g.unit
  apply h.ends _ _ hz
  · intro L
    rw [he,hb,show C.H L + C.H L * (-1) = 0 by ring]
    exact ⟨C.axis L (by linarith [C.Hpos L]) le_rfl,C.axis L (by linarith [C.Hpos L]) le_rfl⟩
  · intro L p hp
    have ht := h.bound (L := L) (by rw [C.coords]; exact hp :
      InP L (C.pt L (D L (C.r C.k) p) (D L (C.r C.a) p) (D L (C.r C.b) p)))
    rw [he,hb] at ht
    linarith [hp (C.r C.a),hp (C.r C.b)]

lemma wall_of_tight (C : Chart F) (i : Fin 3) (fresh : ∀ l, C.r l ≠ w)
    (h : D L w (L.vertex (F.adj C.s i)) = 0) (hu : E F w (C.e i) = 1) : C.Wall i w := by
  refine ⟨?_,fresh,hu⟩
  by_contra hn
  push Not at hn
  exact (sub_pos.mpr (L.vertex_strict _ _ hn)).ne' h

lemma Triangle.negative (h : C.Triangle w) (ha : C.A L = 1) (hb : C.slope w < 0)
    (hz : InP (P.add Q) z) : Split P Q z := by
  have ht := InP.step L C.s C.k w
  rw [D_add,h.left.size] at ht
  change 0 ≤ C.A L - E F w (C.e C.k) at ht
  unfold slope at hb
  have hu : E F w (C.e C.k) = 1 := by omega
  apply simplex h _ hz
  exact C.wall_of_tight C.k h.left.fresh
    (step_tight (L := L) (σ := C.s) (j := C.k) (by rw [D_add,h.left.size]; change C.A L - E F w (C.e C.k) = 0; omega)) hu

lemma thin_step (hn : ¬ Reaches L w) (s : F.ConeIdx) (m : Fin 3) :
    D L w (L.vertex s + F.edgeStep s m) ≤ 1 := by
  have ha : D L w (L.vertex s) ≤ 1 := by
    by_contra! hg; exact hn ⟨s,show 2 ≤ D L w (L.vertex s) by omega⟩
  have hb : D L w (L.vertex (F.adj s m)) ≤ 1 := by
    by_contra! hg; exact hn ⟨_,show 2 ≤ D L w (L.vertex (F.adj s m)) by omega⟩
  rw [L.vertex_adj_eq,D_add,E_mul] at hb
  rw [D_add]
  by_contra! h
  nlinarith [L.edgeLength_pos s m]

lemma thin_H (C : Chart F) (hn : ¬ Reaches L (C.r C.k)) : C.H L = 1 := by
  have h : ¬2 ≤ C.H L := fun hu => hn ⟨F.adj C.s C.k,hu⟩
  have := C.Hpos L; omega

lemma flat_side (g : C.Wall C.k u) (hki : C.k ≠ i) (hkj : C.k ≠ j) (hij : i ≠ j)
    (hn : ¬ Reaches L (C.r C.k)) (hs : InP L (L.vertex C.s + C.e C.k + C.e i)) :
    E F u (C.e i) = 0 := by
  have ht := hs u
  erw [D_add,D_add,g.size,g.unit,show C.len L C.k = 1 from C.thin_H hn] at ht
  obtain ⟨m,hm⟩ := g.next hki hkj hij
  have hh := thin_step hn (F.adj C.s C.k) m
  rw [L.vertex_adj_eq,hm] at hh
  have he : E F (C.r C.k) (C.e i) = 0 := by simp [E,r,e,F.intPairing_coneRay_edgeStep,hki]
  have hf : E F (C.r C.k) (C.e C.k) = -1 := by simp [E,r,e,F.intPairing_coneRay_edgeStep]
  have hx : E F (C.r C.k) (C.e i - E F u (C.e i) • C.e C.k) =
      E F (C.r C.k) (C.e i) - E F u (C.e i) * E F (C.r C.k) (C.e C.k) := by
    unfold E; rw [intPairing_sub_right,intPairing_smul_right]
  erw [D_add,hx,D_add,E_mul,he,hf,show D L (C.r C.k) (L.vertex C.s) = 0 from D_tight _ _ _,show L.edgeLength C.s C.k = 1 from C.thin_H hn] at hh
  omega

/-- A leaving edge from each base corner reaches the same parallel cap.
    Transfer the incidence at its endpoint before varying the supports. -/
lemma end_side (g : C.Wall C.k u) (hi : C.Wall i w)
    (hki : C.k ≠ i) (hkj : C.k ≠ j) (hij : i ≠ j)
    (hn : ¬ Reaches L (C.r C.k)) (hu : E F u (C.e i) = 0) (M : SmoothPolytope F) :
    InP M (M.vertex C.s + C.H M • C.e C.k + (C.len M i + C.H M*C.slope w) • C.e i) := by
  obtain ⟨m,hm⟩ := hi.next hki.symm hij hkj
  have ht : D L u (L.vertex (F.adj C.s i) + F.edgeStep (F.adj C.s i) m) = 0 := by
    erw [L.vertex_adj_eq,hm,D_add,D_add,E_mul,g.size,show C.len L C.k = 1 from C.thin_H hn,show E F u (F.edgeStep C.s i) = 0 from hu]
    have he : E F u (C.e C.k - E F w (C.e C.k) • C.e i) =
        E F u (C.e C.k) - E F w (C.e C.k)*E F u (C.e i) := by
      unfold E; rw [intPairing_sub_right,intPairing_smul_right]
    rw [he,g.unit,hu]; ring
  have hv := transfer (step_tight ht) M
  have hp := InP.vert M (F.adj (F.adj C.s i) m)
  rw [M.vertex_adj_eq,M.vertex_adj_eq,hm] at hv hp
  have he : E F u (C.e C.k - E F w (C.e C.k) • C.e i) =
      E F u (C.e C.k) - E F w (C.e C.k)*E F u (C.e i) := by
    unfold E; rw [intPairing_sub_right,intPairing_smul_right]
  erw [D_add,E_mul,he,D_add,E_mul,g.size,g.unit,hu] at hv
  have heq : M.edgeLength (F.adj C.s i) m = C.H M := by unfold H; linarith
  rw [heq] at hp
  convert hp using 1
  simp only [slope,mul_neg,← sub_eq_add_neg,sub_smul,smul_sub,mul_smul,e,len]
  abel

lemma Triangle.thin (h : C.Triangle w) (hn : ¬ Reaches L (C.r C.k)) (hb : 1 ≤ C.slope w)
    (hz : InP (P.add Q) z) : Split P Q z := by
  obtain ⟨u,g⟩ := C.wall C.k
  have ha := flat_side g C.ka C.kb C.ab hn (by
    simpa [pt] using h.one L (y := 1) (t := 0) (by decide) le_rfl (by linarith [C.Apos L]))
  have hc := flat_side g C.kb C.ka C.ab.symm hn (by
    simpa [pt] using h.one L (y := 0) (t := 1) le_rfl (by decide) (by linarith [C.Apos L]))
  apply h.ends _ _ hz
  · intro M
    constructor
    · simpa [pt,A] using end_side g h.left C.ka C.kb C.ab hn ha M
    · simpa [pt,h.eq M] using end_side g h.right C.kb C.ka C.ab.symm hn hc M
  · intro M p hp
    have ht := hp u
    conv at ht => arg 2; arg 3; rw [← C.coords M p]
    rw [row,g.size,g.unit,ha,hc] at ht
    unfold H; linarith

end OdaSelf.Chart
