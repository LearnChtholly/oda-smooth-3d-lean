import OdaSelf.Chart
import OdaSelf.Shear
noncomputable section
namespace OdaSelf
variable {F : SmoothFan} {L P Q : SmoothPolytope F} {z : Z}
namespace Chart
variable {C : Chart F}

structure Wall (C : Chart F) (j : Fin 3) (w : F.RayIdx) : Prop where
  atEnd : ∃ l, F.coneRays (F.adj C.s j) l = w
  fresh : ∀ l, C.r l ≠ w
  unit : E F w (C.e j) = 1

lemma wall (C : Chart F) (j : Fin 3) : ∃ w, C.Wall j w := by
  obtain ⟨o,h,g⟩ := F.adj_opp_pairing C.s j
  exact ⟨_,⟨o,rfl⟩,h,g⟩

variable {i j l : Fin 3} {w : F.RayIdx}
lemma Wall.size (h : C.Wall i w) (L : SmoothPolytope F) :
    D L w (L.vertex C.s) = C.len L i := by
  obtain ⟨m,hm⟩ := h.atEnd
  have ht := D_tight L (F.adj C.s i) m
  rw [hm,L.vertex_adj_eq,D_add,E_mul,h.unit,mul_one] at ht
  exact sub_eq_zero.mp ht

lemma Wall.next (h : C.Wall i w) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l) :
    ∃ m, F.edgeStep (F.adj C.s i) m = C.e j - E F w (C.e j) • C.e i := by
  obtain ⟨o,m,n,hom,hon,hmn,hm,hn,_,_,_,he,_⟩ := adj_cone_data F C.s hij hil hjl
  obtain ⟨p,hp⟩ := h.atEnd
  rcases fin3_exhaust hom hon hmn p with rfl|rfl|rfl
  · rw [hp] at he; exact ⟨m,he⟩
  · exact (h.fresh j (hm.symm.trans hp)).elim
  · exact (h.fresh l (hn.symm.trans hp)).elim

lemma Wall.turn (h : C.Wall i w) (hij : i ≠ j) (hil : i ≠ l) (hjl : j ≠ l)
    (L : SmoothPolytope F) :
    InP L (L.vertex C.s + C.e j + (C.len L i - E F w (C.e j)) • C.e i) := by
  obtain ⟨m,hm⟩ := h.next hij hil hjl
  have ht := InP.step L (F.adj C.s i) m
  rw [L.vertex_adj_eq,hm] at ht
  convert ht using 1
  rw [sub_smul]
  unfold e len
  abel

structure Triangle (C : Chart F) (w : F.RayIdx) : Prop where
  left : C.Wall C.a w
  right : C.Wall C.b w

def slope (C : Chart F) (w : F.RayIdx) := -E F w (C.e C.k)
abbrev A (C : Chart F) (L : SmoothPolytope F) := C.len L C.a
abbrev H (C : Chart F) (L : SmoothPolytope F) := C.len L C.k

lemma Apos (C : Chart F) (L : SmoothPolytope F) : 1 ≤ C.A L := L.edgeLength_pos _ _
lemma Hpos (C : Chart F) (L : SmoothPolytope F) : 1 ≤ C.H L := L.edgeLength_pos _ _
lemma len_add (C : Chart F) (P Q : SmoothPolytope F) (j) :
    C.len (P.add Q) j = C.len P j + C.len Q j := by
  simp only [len,SmoothPolytope.edgeLength,SmoothPolytope.add,intPairing_add_right]
  ring
lemma Triangle.eq (h : C.Triangle w) (L : SmoothPolytope F) : C.len L C.b = C.A L :=
  (h.right.size L).symm.trans (h.left.size L)
lemma Triangle.bound (h : C.Triangle w) {X Y T : ℤ} (hz : InP L (C.pt L X Y T)) :
    Y+T ≤ C.A L + X * C.slope w := by
  have hu := hz w
  rw [row,h.left.size,h.left.unit,h.right.unit] at hu
  unfold A slope
  linarith

lemma axis (C : Chart F) (L : SmoothPolytope F) {x : ℤ} (hx : 0 ≤ x) (hx' : x ≤ C.H L) :
    InP L (C.pt L x 0 0) := by
  have hv := InP.vert L (F.adj C.s C.k)
  rw [L.vertex_adj_eq] at hv
  simpa [pt,e] using interval (InP.vert L C.s) hv hx hx'

lemma Triangle.base (h : C.Triangle w) (L : SmoothPolytope F) {y t : ℤ}
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y+t ≤ C.A L) : InP L (C.pt L 0 y t) := by
  refine C.section_mem L (C.axis L le_rfl (by linarith [C.Hpos L])) ?_ ?_ hy ht hs
  · simpa [pt,A,e,len,L.vertex_adj_eq] using InP.vert L (F.adj C.s C.a)
  · rw [← h.eq L]
    simpa [pt,e,len,L.vertex_adj_eq] using InP.vert L (F.adj C.s C.b)

lemma Triangle.one (h : C.Triangle w) (L : SmoothPolytope F) {y t : ℤ}
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y+t ≤ C.A L + C.slope w) :
    InP L (C.pt L 1 y t) := by
  refine C.section_mem L (C.axis L (by decide) (C.Hpos L)) ?_ ?_ hy ht hs
  · simpa [pt,A,slope,sub_eq_add_neg] using h.left.turn C.ka.symm C.ab C.kb L
  · simpa [pt,h.eq L,slope,sub_eq_add_neg] using h.right.turn C.kb.symm C.ab.symm C.ka L

lemma Triangle.shallow (h : C.Triangle w) (hz : InP (P.add Q) z)
    (hx : D (P.add Q) (C.r C.k) z ≤ 1) : Split P Q z := by
  let X := D (P.add Q) (C.r C.k) z
  have hx0 : 0 ≤ X := hz _
  have hx1 : X ≤ 1 := hx
  have hs := h.bound (L := P.add Q) (by rw [C.coords]; exact hz :
    InP (P.add Q) (C.pt (P.add Q) X (D (P.add Q) (C.r C.a) z) (D (P.add Q) (C.r C.b) z)))
  have hp := h.bound (C.axis P hx0 (hx1.trans (C.Hpos P)))
  rw [show C.A (P.add Q) = C.A P + C.A Q from C.len_add P Q C.a] at hs
  obtain ⟨y,t,hy,ht,hyt,hv,hu,hs'⟩ := alloc (A := C.A P + X*C.slope w) (B := C.A Q)
    (by linarith) (by linarith [C.Apos Q]) (hz (C.r C.a)) (hz (C.r C.b)) (by linarith)
  apply C.splitAt (C.coords (P.add Q) z) (x := X) (y := y) (t := t)
  · rcases show X = 0 ∨ X = 1 by omega with hX | hX
    · rw [hX] at hyt ⊢; exact h.base P hy ht (by simpa using hyt)
    · rw [hX] at hyt ⊢; exact h.one P hy ht (by simpa using hyt)
  · change InP Q (C.pt Q (X-X) _ _)
    rw [sub_self]; exact h.base Q hv hu hs'

/-- A triangle and a parallel cap, including the simplex where the far end collapses. -/
lemma Triangle.parallel (h : C.Triangle w)
    (full : ∀ (L : SmoothPolytope F) (x : ℤ), 0 ≤ x → x ≤ C.H L →
      ∀ y t : ℤ, 0 ≤ y → 0 ≤ t → y+t ≤ C.A L + x*C.slope w → InP L (C.pt L x y t))
    (height : ∀ (L : SmoothPolytope F) (p : Z), InP L p → D L (C.r C.k) p ≤ C.H L)
    (hz : InP (P.add Q) z) : Split P Q z := by
  let X := D (P.add Q) (C.r C.k) z
  let x := min X (C.H P)
  have hX : 0 ≤ X := hz _
  have hi : X ≤ C.H P + C.H Q := (height _ _ hz).trans_eq (C.len_add P Q C.k)
  have hp : 0 ≤ x := le_min hX (by linarith [C.Hpos P])
  have hp' : x ≤ C.H P := min_le_right _ _
  have hq : 0 ≤ X-x := sub_nonneg.mpr (min_le_left _ _)
  have hq' : X-x ≤ C.H Q := by have := C.Hpos Q; unfold x; omega
  have hs := h.bound (L := P.add Q) (by rw [C.coords]; exact hz :
    InP (P.add Q) (C.pt (P.add Q) X (D (P.add Q) (C.r C.a) z) (D (P.add Q) (C.r C.b) z)))
  rw [show C.A (P.add Q) = C.A P + C.A Q from C.len_add P Q C.a] at hs
  obtain ⟨y,t,hy,ht,hyt,hv,hu,hs'⟩ := alloc (A := C.A P + x*C.slope w)
    (B := C.A Q + (X-x)*C.slope w)
    (by simpa using h.bound (C.axis P hp hp')) (by simpa using h.bound (C.axis Q hq hq'))
    (hz (C.r C.a)) (hz (C.r C.b)) (by linarith)
  exact C.splitAt (C.coords _ z) (full P x hp hp' y t hy ht hyt)
    (full Q (X-x) hq hq' _ _ hv hu hs')

end Chart
end OdaSelf
