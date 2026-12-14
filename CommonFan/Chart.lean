import CommonFan.Corners
noncomputable section
namespace CommonFan
abbrev Z := Fin 3 → ℤ
variable {F : SmoothFan}

def D (L : SmoothPolytope F) (i : F.RayIdx) (p : Z) := L.h i - intPairing (F.ray i) p
def E (F : SmoothFan) (i : F.RayIdx) (v : Z) := intPairing (F.ray i) v
def InP (L : SmoothPolytope F) (p : Z) := ∀ i, 0 ≤ D L i p
def Split (P Q : SmoothPolytope F) (z : Z) :=
  ∃ p q, InP P p ∧ InP Q q ∧ p + q = z

variable {L P Q : SmoothPolytope F} {z : Z}
lemma in_iff : InP L z ↔ toReal z ∈ L.toSet := by
  constructor
  · intro h i
    rw [pairing_toReal]
    exact_mod_cast sub_nonneg.mp (h i)
  · intro h i
    have hi := h i
    rw [pairing_toReal] at hi
    apply sub_nonneg.mpr
    exact_mod_cast hi

lemma Split.flip (h : Split P Q z) : Split Q P z := by
  obtain ⟨p,q,hp,hq,rfl⟩ := h
  exact ⟨q,p,hq,hp,add_comm _ _⟩

lemma InP.vert (L : SmoothPolytope F) (σ : F.ConeIdx) : InP L (L.vertex σ) :=
  in_iff.mpr (L.vertex_mem σ)
lemma InP.step (L : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3) :
    InP L (L.vertex σ + F.edgeStep σ j) := in_iff.mpr (L.first_step_mem σ j)

@[simp] lemma D_add (L : SmoothPolytope F) (i : F.RayIdx) (p v : Z) :
    D L i (p + v) = D L i p - E F i v := by
  unfold D E
  rw [intPairing_add_right]; ring
@[simp] lemma E_mul (i : F.RayIdx) (v : Z) (n : ℤ) : E F i (n • v) = n * E F i v :=
  intPairing_smul_right _ _ _
@[simp] lemma D_tight (L : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3) :
    D L (F.coneRays σ j) (L.vertex σ) = 0 := sub_eq_zero.mpr (L.vertex_tight σ j).symm

lemma transfer {σ : F.ConeIdx} {i : F.RayIdx} (h : D L i (L.vertex σ) = 0)
    (Q : SmoothPolytope F) : D Q i (Q.vertex σ) = 0 := by
  by_cases hi : ∃ j, F.coneRays σ j = i
  · obtain ⟨j,rfl⟩ := hi
    exact D_tight _ _ _
  push Not at hi
  exact False.elim ((sub_pos.mpr (L.vertex_strict σ i hi)).ne' h)

lemma step_tight {σ : F.ConeIdx} {j : Fin 3} {i : F.RayIdx}
    (h : D L i (L.vertex σ + F.edgeStep σ j) = 0) :
    D L i (L.vertex (F.adj σ j)) = 0 := by
  have h0 := InP.vert L σ i
  have h1 := InP.vert L (F.adj σ j) i
  rw [D_add] at h
  rw [L.vertex_adj_eq,D_add,E_mul] at h1 ⊢
  nlinarith [L.edgeLength_pos σ j]

lemma interval {p v : Z} {a x : ℤ} (h0 : InP L p) (ha : InP L (p + a • v))
    (hx : 0 ≤ x) (hxa : x ≤ a) : InP L (p + x • v) := by
  intro i
  have h := ha i
  simp only [D_add,E_mul] at h ⊢
  rcases le_total 0 (E F i v) with he|he
  · exact sub_nonneg.mpr ((mul_le_mul_of_nonneg_right hxa he).trans (sub_nonneg.mp h))
  · exact sub_nonneg.mpr ((mul_nonpos_of_nonneg_of_nonpos hx he).trans (h0 i))

lemma tri_bound {A y t u v w : ℤ} (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y+t ≤ A)
    (h0 : 0 ≤ w) (h1 : 0 ≤ w-A*u) (h2 : 0 ≤ w-A*v) : 0 ≤ w-y*u-t*v := by
  rcases le_total u v with huv|huv
  · rcases le_total 0 v with hv|hv
    · nlinarith only [h2,mul_le_mul_of_nonneg_right hs hv,mul_le_mul_of_nonneg_left huv hy]
    · nlinarith only [h0,mul_nonpos_of_nonneg_of_nonpos ht hv,
        mul_nonpos_of_nonneg_of_nonpos hy (huv.trans hv)]
  · rcases le_total 0 u with hu|hu
    · nlinarith only [h1,mul_le_mul_of_nonneg_right hs hu,mul_le_mul_of_nonneg_left huv ht]
    · nlinarith only [h0,mul_nonpos_of_nonneg_of_nonpos hy hu,
        mul_nonpos_of_nonneg_of_nonpos ht (huv.trans hu)]

lemma alloc {A B y t : ℤ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y+t ≤ A+B) :
    ∃ u v : ℤ, 0 ≤ u ∧ 0 ≤ v ∧ u+v ≤ A ∧ 0 ≤ y-u ∧ 0 ≤ t-v ∧ y-u+(t-v) ≤ B := by
  exact ⟨min A y,min (A-min A y) t,by omega,by omega,by omega,by omega,by omega,by omega⟩

structure Chart (F : SmoothFan) where
  s : F.ConeIdx
  k : Fin 3
  a : Fin 3
  b : Fin 3
  ka : k ≠ a
  kb : k ≠ b
  ab : a ≠ b

namespace Chart
variable (C : Chart F)
abbrev r (j : Fin 3) := F.coneRays C.s j
abbrev e (j : Fin 3) := F.edgeStep C.s j
abbrev len (L : SmoothPolytope F) (j : Fin 3) := L.edgeLength C.s j
def pt (L : SmoothPolytope F) (x y t : ℤ) : Z :=
  L.vertex C.s + x • C.e C.k + y • C.e C.a + t • C.e C.b
lemma row (L : SmoothPolytope F) (i : F.RayIdx) (x y t : ℤ) :
    D L i (C.pt L x y t) = D L i (L.vertex C.s) - x * E F i (C.e C.k)
      - y * E F i (C.e C.a) - t * E F i (C.e C.b) := by simp only [pt,D_add,E_mul]
lemma coords (L : SmoothPolytope F) (p : Z) :
    C.pt L (D L (C.r C.k) p) (D L (C.r C.a) p) (D L (C.r C.b) p) = p := by
  have h := F.expand_in_edgeBasis C.s (p - L.vertex C.s)
  have hu : (Finset.univ : Finset (Fin 3)) = {C.k,C.a,C.b} := by
    ext i
    simp only [Finset.mem_univ,Finset.mem_insert,Finset.mem_singleton,true_iff]
    exact fin3_exhaust C.ka C.kb C.ab i
  rw [hu,Finset.sum_insert (by simp [C.ka,C.kb]),Finset.sum_insert (by simp [C.ab]),
    Finset.sum_singleton] at h
  simp only [intPairing_sub_right,L.vertex_tight,neg_sub] at h
  unfold pt D r e
  rw [add_assoc,add_assoc,← h]
  abel

lemma splitAt {X Y T : ℤ} (hz : C.pt (P.add Q) X Y T = z) {x y t : ℤ}
    (hp : InP P (C.pt P x y t)) (hq : InP Q (C.pt Q (X-x) (Y-y) (T-t))) :
    Split P Q z := by
  refine ⟨_,_,hp,hq,?_⟩
  rw [← hz]
  simp only [pt,SmoothPolytope.add,sub_smul]
  abel

lemma section_mem (L : SmoothPolytope F) {x A : ℤ}
    (h0 : InP L (C.pt L x 0 0)) (ha : InP L (C.pt L x A 0)) (hb : InP L (C.pt L x 0 A))
    {y t : ℤ} (hy : 0 ≤ y) (ht : 0 ≤ t) (hs : y+t ≤ A) : InP L (C.pt L x y t) := by
  intro i
  have u := h0 i
  have v := ha i
  have w := hb i
  simp only [row,zero_mul,sub_zero] at u v w ⊢
  exact tri_bound hy ht hs u v w

end Chart
end CommonFan
