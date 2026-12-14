import CommonFan.Main
import Mathlib.LinearAlgebra.TensorProduct.Basic

noncomputable section
open scoped Pointwise TensorProduct
namespace CommonFan
variable {F : SmoothFan}

abbrev LatticePoints (P : SmoothPolytope F) := {p : Z // toReal p ∈ P.toSet}

def monomialIndex (P Q : SmoothPolytope F) (p : LatticePoints P) (q : LatticePoints Q) :
    LatticePoints (P.add Q) := by
  refine ⟨p.val+q.val,fun i => ?_⟩
  rw [toReal_add,pairing_add_right]
  simp only [SmoothPolytope.add,Int.cast_add]
  exact add_le_add (p.property i) (q.property i)

/-- Corollary 8 in monomial coordinates. V, W and U are the spaces of
    sections, and the multiplication map adds the monomial indices. -/
theorem monomial_multiplication_surjective
    (P Q : SmoothPolytope F) {K V W U : Type*} [Field K]
    [AddCommGroup V] [Module K V] [AddCommGroup W] [Module K W]
    [AddCommGroup U] [Module K U]
    (a : LatticePoints P → V) (b : LatticePoints Q → W)
    (c : Module.Basis (LatticePoints (P.add Q)) K U)
    (μ : (V ⊗[K] W) →ₗ[K] U)
    (hμ : ∀ p q, μ (a p ⊗ₜ[K] b q) = c (monomialIndex P Q p q)) :
    Function.Surjective μ := by
  rw [← LinearMap.range_eq_top]
  apply top_unique
  rw [← c.span_eq]
  apply Submodule.span_le.mpr
  rintro _ ⟨z,rfl⟩
  obtain ⟨p,q,hp,hq,he⟩ := oda_equal_smooth_normal_fan P Q z.val z.property
  refine ⟨_,(hμ ⟨p,hp⟩ ⟨q,hq⟩).trans ?_⟩
  exact congrArg c (Subtype.ext he)

/-- Integer decomposition for the ordinary dilate kP. -/
theorem smooth_polytope_idp (P : SmoothPolytope F) (k : ℕ) (hk : 1 ≤ k) (z : Z)
    (hz : toReal z ∈ (k : ℝ) • P.toSet) :
    ∃ pts : Fin k → Z, (∀ j, toReal (pts j) ∈ P.toSet) ∧ ∑ j, pts j = z := by
  obtain ⟨x,hx,he⟩ := hz
  have hb (i : F.RayIdx) : intPairing (F.ray i) z ≤
      ((k - 0 : ℕ) : ℤ) * P.h i + (0 : ℤ) * P.h i := by
    have ha : pairing (toReal (F.ray i)) (toReal z) ≤ (k : ℝ) * P.h i := by
      rw [← he,pairing_smul_right]
      exact mul_le_mul_of_nonneg_left (hx i) (by positivity)
    rw [pairing_toReal] at ha
    simp only [Nat.sub_zero,zero_mul,add_zero]
    exact_mod_cast ha
  obtain ⟨pts,bits,_,hm,hs⟩ := cayley_polytope_idp P P k 0 hk (Nat.zero_le _) z hb
  exact ⟨pts,fun j => by simpa using hm j,hs⟩

abbrev V3 := Fin 3 → ℝ
def cayley (P Q : SmoothPolytope F) : Set (V3 × ℝ) :=
  convexHull ℝ (((fun p => (p,(0 : ℝ))) '' P.toSet) ∪ ((fun q => (q,(1 : ℝ))) '' Q.toSet))

private lemma cayley_bounds (P Q : SmoothPolytope F) {x : V3 × ℝ} (hx : x ∈ cayley P Q) :
    0 ≤ x.2 ∧ x.2 ≤ 1 ∧ ∀ i, pairing (toReal (F.ray i)) x.1 ≤
      (1-x.2)*(P.h i : ℝ) + x.2*(Q.h i : ℝ) := by
  let S : Set (V3 × ℝ) := {x | 0 ≤ x.2 ∧ x.2 ≤ 1 ∧ ∀ i, pairing (toReal (F.ray i)) x.1 ≤
      (1-x.2)*(P.h i : ℝ) + x.2*(Q.h i : ℝ)}
  have hc : Convex ℝ S := by
    rintro a ⟨ha,ha',hpa⟩ b ⟨hb,hb',hpb⟩ u v hu hv huv
    simp only [S,Set.mem_ofPred_eq,Prod.smul_fst,Prod.smul_snd,Prod.fst_add,Prod.snd_add,smul_eq_mul]
    refine ⟨add_nonneg (mul_nonneg hu ha) (mul_nonneg hv hb),?_,?_⟩
    · nlinarith
    · intro i
      rw [pairing_add_right,pairing_smul_right,pairing_smul_right]
      linarith only [mul_le_mul_of_nonneg_left (hpa i) hu,mul_le_mul_of_nonneg_left (hpb i) hv,
        congrArg (· * (P.h i : ℝ)) huv]
  apply convexHull_min _ hc hx
  rintro _ (⟨p,hp,rfl⟩ | ⟨q,hq,rfl⟩)
  · exact ⟨le_rfl,zero_le_one,fun i => by simpa using hp i⟩
  · exact ⟨zero_le_one,le_rfl,fun i => by simpa using hq i⟩

/-- Corollary 8 with the actual convex hull and a lattice target in its k-th dilate. -/
theorem cayley_hull_idp (P Q : SmoothPolytope F) (k : ℕ) (hk : 1 ≤ k) (z : Z × ℤ)
    (hz : (toReal z.1,(z.2 : ℝ)) ∈ (k : ℝ) • cayley P Q) :
    ∃ a : Fin k → Z × ℤ, (∀ j, (toReal (a j).1,((a j).2 : ℝ)) ∈ cayley P Q) ∧
      ∑ j, a j = z := by
  obtain ⟨x,hx,he⟩ := hz
  obtain ⟨h0,h1,hb⟩ := cayley_bounds P Q hx
  have hfst : (k : ℝ) • x.1 = toReal z.1 := congrArg Prod.fst he
  have hsnd : (k : ℝ) * x.2 = z.2 := congrArg Prod.snd he
  have hk0 : 0 ≤ (k : ℝ) := by positivity
  have hr0 : 0 ≤ z.2 := by exact_mod_cast (show 0 ≤ (z.2 : ℝ) by rw [← hsnd]; exact mul_nonneg hk0 h0)
  have hr1 : z.2 ≤ k := by
    exact_mod_cast (show (z.2 : ℝ) ≤ k by nlinarith)
  let r := z.2.toNat
  have hr : r ≤ k := by unfold r; omega
  have hr' : (r : ℤ) = z.2 := by unfold r; omega
  have hle (i : F.RayIdx) : intPairing (F.ray i) z.1 ≤ ((k-r : ℕ) : ℤ)*P.h i + (r : ℤ)*Q.h i := by
    rw [Nat.cast_sub hr,hr']
    have ht := mul_le_mul_of_nonneg_left (hb i) hk0
    rw [← pairing_smul_right,hfst,pairing_toReal] at ht
    have hh : (intPairing (F.ray i) z.1 : ℝ) ≤ ((k : ℝ)-z.2)*P.h i + (z.2 : ℝ)*Q.h i := by
      rw [← hsnd]; linarith only [ht]
    exact_mod_cast hh
  obtain ⟨p,b,hcount,hmem,hsum⟩ := cayley_polytope_idp P Q k r hk hr _ hle
  let bit (j : Fin k) : ℕ := if b j = 0 then 0 else 1
  refine ⟨fun j => (p j,(bit j : ℤ)),?_,?_⟩
  · intro j
    apply subset_convexHull ℝ _
    have hm := hmem j
    by_cases h : b j = 0
    · simp [h] at hm; exact Or.inl ⟨toReal (p j),hm,by simp [bit,h]⟩
    · simp [h] at hm; exact Or.inr ⟨toReal (p j),hm,by simp [bit,h]⟩
  · apply Prod.ext
    · simpa only [Prod.fst_sum] using hsum
    · rw [Prod.snd_sum]
      change ∑ j, (bit j : ℤ) = z.2
      rw [← Nat.cast_sum,show ∑ j, bit j = r from hcount,hr']

end CommonFan
