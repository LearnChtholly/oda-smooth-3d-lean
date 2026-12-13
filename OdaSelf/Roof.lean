import OdaSelf.Elementary
noncomputable section
namespace OdaSelf.Chart
variable {F : SmoothFan} {C : Chart F} {L P Q : SmoothPolytope F} {z : Z}
  {w u : F.RayIdx} {i j : Fin 3}

lemma roof_edge (h : C.Triangle w) (g : C.Wall C.k u)
    (ha : C.A L = 1) (hb : C.slope w = 0)
    (hki : C.k ≠ i) (hkj : C.k ≠ j) (hij : i ≠ j) (hi : E F w (C.e i) = 1)
    (M : SmoothPolytope F) :
    InP M (M.vertex C.s + (C.H M - C.A M * E F u (C.e i)) • C.e C.k + C.A M • C.e i) := by
  obtain ⟨m,hm⟩ := g.next hki hkj hij
  have hk : E F w (C.e C.k) = 0 := neg_eq_zero.mp hb
  have hg : E F w (F.edgeStep (F.adj C.s C.k) m) = 1 := by
    rw [hm]
    unfold E at *
    rw [intPairing_sub_right,intPairing_smul_right,hi,hk]; ring
  have hD (N : SmoothPolytope F) : D N w (N.vertex (F.adj C.s C.k)) = C.A N := by
    rw [N.vertex_adj_eq,D_add,E_mul,h.left.size,show E F w (F.edgeStep C.s C.k) = 0 from hk]
    simp [A]
  have ht : D L w (L.vertex (F.adj C.s C.k) + F.edgeStep (F.adj C.s C.k) m) = 0 := by
    rw [D_add,hD,ha,hg]; ring
  have hv := transfer (step_tight ht) M
  rw [M.vertex_adj_eq,D_add,E_mul,hD,hg] at hv
  have hl : M.edgeLength (F.adj C.s C.k) m = C.A M := by linarith
  have hp := InP.vert M (F.adj (F.adj C.s C.k) m)
  rw [M.vertex_adj_eq,hl,hm,M.vertex_adj_eq] at hp
  convert hp using 1
  simp only [sub_smul,smul_sub,mul_smul,e,H,len]
  abel

def roof (C : Chart F) (u : F.RayIdx) (L : SmoothPolytope F) (y t : ℤ) :=
  C.H L - y * E F u (C.e C.a) - t * E F u (C.e C.b)

lemma roof_mem (h : C.Triangle w) (g : C.Wall C.k u) (ha : C.A L = 1) (hb : C.slope w = 0)
    (M : SmoothPolytope F) {y t : ℤ} (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y+t ≤ C.A M) :
    InP M (C.pt M (C.roof u M y t) y t) := by
  intro r
  have h0 := C.axis M (x := C.H M) (by linarith [C.Hpos M]) le_rfl r
  have h1 : InP M (C.pt M (C.roof u M (C.A M) 0) (C.A M) 0) := by
    simpa [pt,roof] using roof_edge h g ha hb C.ka C.kb C.ab h.left.unit M
  have h2 : InP M (C.pt M (C.roof u M 0 (C.A M)) 0 (C.A M)) := by
    simpa [pt,roof] using roof_edge h g ha hb C.kb C.ka C.ab.symm h.right.unit M
  have hv := h1 r
  have hw := h2 r
  simp only [row,roof,zero_mul,sub_zero] at h0 hv hw ⊢
  have hh := tri_bound (u := E F r (C.e C.a) - E F u (C.e C.a) * E F r (C.e C.k))
    (v := E F r (C.e C.b) - E F u (C.e C.b) * E F r (C.e C.k))
    hy ht hs h0 (by linarith only [hv]) (by linarith only [hw])
  linarith only [hh]

lemma under (_h : C.Triangle w) (g : C.Wall C.k u) {x y t : ℤ}
    (hp : InP L (C.pt L x y t)) : x ≤ C.roof u L y t := by
  have := hp u
  rw [row,g.size,g.unit] at this
  unfold roof H
  linarith

lemma Triangle.zero (h : C.Triangle w) (ha : C.A L = 1) (hb : C.slope w = 0)
    (hz : InP (P.add Q) z) : Split P Q z := by
  obtain ⟨u,g⟩ := C.wall C.k
  let X := D (P.add Q) (C.r C.k) z
  let Y := D (P.add Q) (C.r C.a) z
  let T := D (P.add Q) (C.r C.b) z
  have hm : InP (P.add Q) (C.pt (P.add Q) X Y T) := (C.coords _ z).symm ▸ hz
  have hs := h.bound hm
  rw [hb,show C.A (P.add Q) = C.A P + C.A Q from C.len_add P Q C.a,mul_zero,add_zero] at hs
  obtain ⟨y,t,hy,ht,hyt,hv,hr,hs'⟩ := alloc (A := C.A P) (B := C.A Q)
    (by linarith [C.Apos P]) (by linarith [C.Apos Q]) (hz _) (hz _) hs
  have hh : X ≤ C.roof u P y t + C.roof u Q (Y-y) (T-t) := by
    have hu := under h g hm
    unfold roof H at *
    rw [C.len_add] at hu
    linarith
  have hp := under h g (h.base P hy ht hyt)
  have hq := under h g (h.base Q hv hr hs')
  have hx : 0 ≤ X := hz _
  have fill (N : SmoothPolytope F) {x y t : ℤ} (hy : 0 ≤ y) (ht : 0 ≤ t)
      (hs : y+t ≤ C.A N) (hx : 0 ≤ x) (hx' : x ≤ C.roof u N y t) : InP N (C.pt N x y t) := by
    intro r
    have h0 := h.base N hy ht hs r
    have h1 := roof_mem h g ha hb N hy ht hs r
    simp only [row,zero_mul,sub_zero] at h0 h1 ⊢
    have := affine_nonneg (b := -E F r (C.e C.k)) hx hx' h0 (by linarith only [h1])
    linarith only [this]
  change 0 ≤ C.roof u Q (Y-y) (T-t) at hq
  let x := min X (C.roof u P y t)
  exact C.splitAt (C.coords _ z) (fill P hy ht hyt (le_min hx hp) (min_le_right _ _))
    (fill Q hv hr hs' (show 0 ≤ X-x by unfold x; omega) (by change X-x ≤ C.roof u Q (Y-y) (T-t); unfold x; omega))
end OdaSelf.Chart
