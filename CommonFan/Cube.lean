import CommonFan.Levels
import CommonFan.TwoPlanes
noncomputable section
namespace CommonFan
variable {F : SmoothFan} {L P Q : SmoothPolytope F} {z : Z}

def Squares (L : SmoothPolytope F) (s : F.ConeIdx) :=
  ∀ i j, i ≠ j → InP L (L.vertex s + F.edgeStep s i + F.edgeStep s j)

lemma frame (s : F.ConeIdx) (k : Fin 3) : ∃ C : Chart F, C.s = s ∧ C.k = k := by
  fin_cases k
  · exact ⟨⟨s,0,1,2,by decide,by decide,by decide⟩,rfl,rfl⟩
  · exact ⟨⟨s,1,0,2,by decide,by decide,by decide⟩,rfl,rfl⟩
  · exact ⟨⟨s,2,0,1,by decide,by decide,by decide⟩,rfl,rfl⟩

namespace Chart
variable {C : Chart F} {i j : Fin 3} {u : F.RayIdx}

lemma cap_coord (g : C.Wall C.k u) (hki : C.k ≠ i) (hkj : C.k ≠ j) (hij : i ≠ j)
    (sq : Squares L C.s) (hH : C.H L = 2)
    (bd : ∀ p, InP L p → D L (C.r i) p + D L (C.r C.k) p ≤ 2) :
    E F u (C.e i) = 1 := by
  have ha := sq C.k i hki u
  have hd : D L u (L.vertex C.s) = 2 := (g.size L).trans hH
  change 0 ≤ D L u (L.vertex C.s + C.e C.k + C.e i) at ha
  rw [D_add,D_add,hd,g.unit] at ha
  have hh := bd _ (g.turn hki hkj hij L)
  have he : C.len L C.k = 2 := hH
  simp only [D_add,E_mul,he] at hh
  have h1 : E F (C.r C.k) (C.e i) = 0 := by simp [E,r,e,F.intPairing_coneRay_edgeStep,hki]
  have h2 : E F (C.r C.k) (C.e C.k) = -1 := by simp [E,r,e,F.intPairing_coneRay_edgeStep]
  have h3 : E F (C.r i) (C.e C.k) = 0 := by simp [E,r,e,F.intPairing_coneRay_edgeStep,hki.symm]
  have h4 : E F (C.r i) (C.e i) = -1 := by simp [E,r,e,F.intPairing_coneRay_edgeStep]
  rw [h1,h2,h3,h4,show D L (C.r i) (L.vertex C.s) = 0 from D_tight _ _ _,
    show D L (C.r C.k) (L.vertex C.s) = 0 from D_tight _ _ _] at hh
  linarith

lemma length_two (C : Chart F) (L : SmoothPolytope F) (i : Fin 3)
    (hp : InP L (L.vertex C.s + (2 : ℤ) • C.e i))
    (le : C.len L i ≤ 2) : C.len L i = 2 := by
  obtain ⟨w,g⟩ := C.wall i
  have h := hp w
  rw [D_add,E_mul,g.unit,g.size] at h
  linarith

lemma obstructed (C : Chart F) (sq : Squares L C.s)
    (reach : ∀ i, Reaches L (C.r i)) (u : F.RayIdx)
    (pos : ∀ i, 1 ≤ E F u (C.e i))
    (peak : ∀ i, E F u (C.e i) ≤ E F u (C.e C.k))
    (cut : D L u (L.vertex C.s) < E F u (C.e C.k) + E F u (C.e C.a) + E F u (C.e C.b)) :
    TwoPlanes L (C.r C.k) := by
  have sec (p : Z) (hp : InP L p) (hone : D L (C.r C.a) p = 1 ∨ D L (C.r C.b) p = 1) :
      D L (C.r C.k) p ≤ 1 := by
    have hv : 0 ≤ D L u (C.pt L (D L (C.r C.k) p) (D L (C.r C.a) p) (D L (C.r C.b) p)) :=
      by rw [C.coords]; exact hp u
    rw [row] at hv
    by_contra! hg
    have h2 : 2 ≤ D L (C.r C.k) p := by omega
    have hmul := mul_le_mul_of_nonneg_right h2 (show 0 ≤ E F u (C.e C.k) by linarith [pos C.k])
    rcases hone with h|h
    · rw [h] at hv
      linarith only [hv,hmul,cut,peak C.b,
        mul_nonneg (hp (C.r C.b)) (show 0 ≤ E F u (C.e C.b) by linarith [pos C.b])]
    · rw [h] at hv
      linarith only [hv,hmul,cut,peak C.a,
        mul_nonneg (hp (C.r C.a)) (show 0 ≤ E F u (C.e C.a) by linarith [pos C.a])]
  have base (i) (hi : C.k ≠ i) :
      ∃ v, D L (C.r i) (L.vertex v) = 0 ∧ 1 ≤ D L (C.r C.k) (L.vertex v) := by
    refine ⟨F.adj C.s C.k,?_,C.Hpos L⟩
    rw [L.vertex_adj_eq,D_add,E_mul]
    simp [r,E,F.intPairing_coneRay_edgeStep,hi.symm]
  have ba := pair_le_two (base _ C.ka) (reach _) (reach _) (fun p hp h => sec p hp (.inl h))
  have bb := pair_le_two (base _ C.kb) (reach _) (reach _) (fun p hp h => sec p hp (.inr h))
  obtain ⟨s,hs⟩ := reach C.k
  change 2 ≤ D L (C.r C.k) (L.vertex s) at hs
  have hH : C.H L = 2 := by
    have hp := InP.vert L s
    have ha := ba _ hp
    have hb := bb _ hp
    have h1 := hp (C.r C.a)
    have h2 := hp (C.r C.b)
    apply C.length_two L C.k
    · have he := C.coords L (L.vertex s)
      rw [show D L (C.r C.k) (L.vertex s) = 2 by omega,
        show D L (C.r C.a) (L.vertex s) = 0 by omega,
        show D L (C.r C.b) (L.vertex s) = 0 by omega] at he
      simpa [pt] using (show InP L (C.pt L 2 0 0) by rw [he]; exact hp)
    · have h := ba _ (InP.vert L (F.adj C.s C.k))
      exact le_trans (le_add_of_nonneg_left (InP.vert L _ (C.r C.a))) h
  obtain ⟨w,g⟩ := C.wall C.k
  have h1 := cap_coord g C.ka C.kb C.ab sq hH ba
  have h2 := cap_coord g C.kb C.ka C.ab.symm sq hH bb
  have bound (p : Z) (hp : InP L p) :
      D L (C.r C.k) p + D L (C.r C.a) p + D L (C.r C.b) p ≤ 2 := by
    have hv : 0 ≤ D L w (C.pt L (D L (C.r C.k) p) (D L (C.r C.a) p) (D L (C.r C.b) p)) :=
      by rw [C.coords]; exact hp w
    rw [row,g.unit,h1,h2,show D L w (L.vertex C.s) = 2 from (g.size L).trans hH] at hv
    linarith
  have ha2 : InP L (C.pt L 0 2 0) := by
    obtain ⟨v,hv⟩ := reach C.a
    change 2 ≤ D L (C.r C.a) (L.vertex v) at hv
    have hp := InP.vert L v
    have := bound _ hp
    have hk := hp (C.r C.k)
    have hb := hp (C.r C.b)
    have he := C.coords L (L.vertex v)
    rw [show D L (C.r C.k) (L.vertex v) = 0 by omega,show D L (C.r C.a) (L.vertex v) = 2 by omega,
      show D L (C.r C.b) (L.vertex v) = 0 by omega] at he
    rw [he]; exact hp
  have hb2 : InP L (C.pt L 0 0 2) := by
    obtain ⟨v,hv⟩ := reach C.b
    change 2 ≤ D L (C.r C.b) (L.vertex v) at hv
    have hp := InP.vert L v
    have := bound _ hp
    have hk := hp (C.r C.k)
    have ha := hp (C.r C.a)
    have he := C.coords L (L.vertex v)
    rw [show D L (C.r C.k) (L.vertex v) = 0 by omega,show D L (C.r C.a) (L.vertex v) = 0 by omega,
      show D L (C.r C.b) (L.vertex v) = 2 by omega] at he
    rw [he]; exact hp
  have hk2 := C.axis L (x := 2) (by decide) hH.ge
  refine ⟨2,by decide,fun t => ?_⟩
  have hp := InP.vert L t
  have hsum := bound _ hp
  have hx := hp (C.r C.k)
  have hy := hp (C.r C.a)
  have ht := hp (C.r C.b)
  by_contra! hn
  have hx1 : D L (C.r C.k) (L.vertex t) = 1 := by omega
  -- At height one, a putative vertex is a midpoint with 2eₖ.
  have hm : ∃ q, InP L q ∧ L.vertex t + L.vertex t = C.pt L 2 0 0 + q := by
    have hpt := C.coords L (L.vertex t)
    rw [hx1] at hpt
    rcases (show (D L (C.r C.a) (L.vertex t) = 0 ∧ D L (C.r C.b) (L.vertex t) = 0) ∨
        (D L (C.r C.a) (L.vertex t) = 1 ∧ D L (C.r C.b) (L.vertex t) = 0) ∨
        (D L (C.r C.a) (L.vertex t) = 0 ∧ D L (C.r C.b) (L.vertex t) = 1) by omega) with
      ⟨h,h'⟩|⟨h,h'⟩|⟨h,h'⟩
    · refine ⟨_,InP.vert L C.s,?_⟩
      rw [h,h'] at hpt; rw [← hpt]; simp only [pt,zero_smul,one_smul,two_smul]; abel
    · refine ⟨_,ha2,?_⟩
      rw [h,h'] at hpt; rw [← hpt]; simp only [pt,zero_smul,one_smul,two_smul]; abel
    · refine ⟨_,hb2,?_⟩
      rw [h,h'] at hpt; rw [← hpt]; simp only [pt,zero_smul,one_smul,two_smul]; abel
  obtain ⟨q,hq,hmid⟩ := hm
  have tight (j) : D L (F.coneRays t j) (C.pt L 2 0 0) = 0 := by
    have h := congrArg (intPairing (F.ray (F.coneRays t j))) hmid
    rw [intPairing_add_right,intPairing_add_right,L.vertex_tight] at h
    have hu := hq (F.coneRays t j)
    have hv := hk2 (F.coneRays t j)
    unfold D at hu hv ⊢; linarith
  have he := F.expand_in_edgeBasis t (C.pt L 2 0 0 - L.vertex t)
  have hz (j) : intPairing (F.ray (F.coneRays t j)) (C.pt L 2 0 0) = L.h (F.coneRays t j) :=
    (sub_eq_zero.mp (tight j)).symm
  simp [intPairing_sub_right,hz,L.vertex_tight] at he
  rw [← sub_eq_zero.mp he] at hx1
  simp only [pt,zero_smul,add_zero,D_add,E_mul] at hx1
  have hh : E F (C.r C.k) (C.e C.k) = -1 := by simp [E,r,e,F.intPairing_coneRay_edgeStep]
  rw [hh,show D L (C.r C.k) (L.vertex C.s) = 0 from D_tight _ _ _] at hx1
  omega
end Chart
end CommonFan
