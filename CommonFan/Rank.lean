import CommonFan.Defs
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

noncomputable section
open Module Submodule Matrix
open scoped Classical
namespace CommonFan

variable {d : ℕ} {I : Type*} [Fintype I]
abbrev Space (d : ℕ) := Fin d → ℝ

/-- Equation (1). Repeated or zero vectors are allowed. -/
def RankCondition (v : I → Space d) (w : I → ℝ) : Prop :=
  ∀ W : Submodule ℝ (Space d), W ≠ ⊤ →
    (d : ℝ) - finrank ℝ W ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ∉ W), w i

namespace RankCondition
variable {v : I → Space d} {w : I → ℝ}

/-- Greedy selection in the quotient by W. Subtracting the least available cost
    accounts for one level of the telescoping product in the proof of Theorem 2. -/
lemma extend (hw : ∀ i, 0 ≤ w i) (hr : RankCondition v w) (n : ℕ)
    (W : Submodule ℝ (Space d)) (hd : finrank ℝ W + n = d)
    (c : I → ℝ) (hc : ∀ i, v i ∉ W → 0 ≤ c i) :
    ∃ S : Finset I, S.card = n ∧ (∀ i ∈ S, v i ∉ W) ∧
      W ⊔ span ℝ (v '' (S : Set I)) = ⊤ ∧
      ∑ i ∈ S, c i ≤ ∑ i ∈ Finset.univ.filter (fun i => v i ∉ W), w i * c i := by
  induction n generalizing W c with
  | zero =>
    have he : W = ⊤ := Submodule.eq_top_of_finrank_eq (by simpa [Space] using hd)
    subst W
    exact ⟨∅,by simp⟩
  | succ n ih =>
    have hne : W ≠ ⊤ := by
      intro h; rw [h] at hd; simp [Space] at hd
    let T := Finset.univ.filter (fun i => v i ∉ W)
    have hT : (n : ℝ) + 1 ≤ ∑ i ∈ T, w i := by
      have hh : (finrank ℝ W : ℝ) + ((n : ℝ) + 1) = d := by exact_mod_cast hd
      dsimp [T]; linarith only [hr W hne,hh]
    have ht : T.Nonempty := by
      by_contra! ht
      rw [ht,Finset.sum_empty] at hT
      linarith [Nat.cast_nonneg (α := ℝ) n]
    obtain ⟨k,hk,hmin⟩ := T.exists_min_image c ht
    have hk' := (Finset.mem_filter.mp hk).2
    let U := W ⊔ span ℝ {v k}
    have wl : W ≤ U := le_sup_left
    have hu : v k ∈ U := Submodule.mem_sup_right (subset_span (Set.mem_singleton _))
    have sub (i) (hi : v i ∉ U) : i ∈ T :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _,fun h => hi (wl h)⟩
    have dim : finrank ℝ U + n = d := by
      dsimp [U]
      rw [Submodule.finrank_sup_span_singleton hk']
      omega
    obtain ⟨S,hs,ho,hsp,hb⟩ := ih U dim (fun i => c i - c k)
      (fun i hi => sub_nonneg.mpr (hmin i (sub i hi)))
    have hn : k ∉ S := fun h => ho k h hu
    refine ⟨insert k S,by rw [Finset.card_insert_of_notMem hn,hs],?_,?_,?_⟩
    · intro i hi
      rcases Finset.mem_insert.mp hi with rfl|h
      · exact hk'
      · exact fun h' => ho i h (wl h')
    · rw [Finset.coe_insert,Set.image_insert_eq,Submodule.span_insert,← sup_assoc]
      exact hsp
    · have hsum := Finset.sum_le_sum_of_subset_of_nonneg
        (s := Finset.univ.filter (fun i => v i ∉ U)) (t := T)
        (f := fun i => w i * (c i - c k))
        (fun i hi => sub i (Finset.mem_filter.mp hi).2)
        (fun i hi _ => mul_nonneg (hw i) (sub_nonneg.mpr (hmin i hi)))
      have bound := hb.trans hsum
      rw [Finset.sum_sub_distrib,Finset.sum_const,hs,nsmul_eq_mul] at bound
      simp only [mul_sub,Finset.sum_sub_distrib,← Finset.sum_mul] at bound
      rw [Finset.sum_insert hn]
      change _ ≤ ∑ i ∈ T, w i * c i
      linarith only [bound,mul_le_mul_of_nonneg_right hT (hc k hk')]

lemma greedy (hw : ∀ i, 0 ≤ w i) (hr : RankCondition v w)
    (t : I → ℝ) (ht : ∀ i, t i ≤ 0) :
    ∃ f : Fin d ↪ I, (Matrix.of (fun j => v (f j))).det ≠ 0 ∧
      ∑ i, w i * t i ≤ ∑ j, t (f j) := by
  obtain ⟨S,hs,_,hsp,hc⟩ := hr.extend hw d ⊥ (by simp) (fun i => -t i)
    (fun i _ => neg_nonneg.mpr (ht i))
  rw [bot_sup_eq] at hsp
  let e : Fin d ≃ S := (Finset.equivFinOfCardEq hs).symm
  let f : Fin d ↪ I := e.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨f,?_,?_⟩
  · intro hz
    obtain ⟨x,hx,hzero⟩ := Matrix.exists_mulVec_eq_zero_iff.mpr hz
    have hall (p : Space d) : p ⬝ᵥ x = 0 := by
      have hp : p ∈ span ℝ (v '' (S : Set I)) := hsp.symm ▸ Submodule.mem_top
      induction hp using Submodule.span_induction with
      | mem p h =>
        obtain ⟨i,hi,rfl⟩ := h
        obtain ⟨j,hj⟩ := e.surjective ⟨i,hi⟩
        have he : f j = i := congrArg Subtype.val hj
        rw [← he]; exact congrFun hzero j
      | zero => simp
      | add a b _ _ ha hb => rw [add_dotProduct,ha,hb,zero_add]
      | smul a b _ hb => rw [smul_dotProduct,hb,smul_zero]
    apply hx
    ext j
    simpa [dotProduct,Pi.single_apply] using hall (Pi.single j 1)
  · have hfull := Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset
        (fun i => v i ∉ (⊥ : Submodule ℝ (Space d))) Finset.univ)
        (f := fun i => w i * -t i) (fun i _ _ => mul_nonneg (hw i) (neg_nonneg.mpr (ht i)))
    have h := hc.trans hfull
    simp only [mul_neg,Finset.sum_neg_distrib,neg_le_neg_iff] at h
    have hsum : ∑ j, t (f j) = ∑ i ∈ S, t i := by
      change ∑ j, t (e j).val = _
      rw [Equiv.sum_comp e (fun i : S => t i.val)]
      exact Finset.sum_attach S t
    rwa [hsum]

end RankCondition
end CommonFan
