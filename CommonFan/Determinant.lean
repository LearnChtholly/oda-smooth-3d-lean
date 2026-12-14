import CommonFan.Metric
import CommonFan.Rank

noncomputable section
open scoped Matrix
namespace CommonFan
namespace Zonotope

variable {d : ℕ} {I : Type*} [Fintype I]

def gram (v : I → Fin d → ℤ) (t : I → ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  ∑ i, Real.exp (t i) • Matrix.vecMulVec (toReal (v i)) (toReal (v i))

/-- A single integral basis block suffices for the determinant estimate.
    The complementary summands are positive semidefinite. -/
lemma block (v : I → Fin d → ℤ) (t : I → ℝ) (f : Fin d ↪ I)
    (hf : (Matrix.of (fun j => toReal (v (f j)))).det ≠ 0) :
    (gram v t).PosDef ∧ ∑ j, t (f j) ≤ Real.log (gram v t).det := by
  classical
  let M := Matrix.of (fun j => v (f j))
  let N := Matrix.of (fun j => toReal (v (f j)))
  have cast : N.det = (M.det : ℝ) := ((Int.castRingHom ℝ).map_det M).symm
  have hd : 1 ≤ N.det ^ 2 := by
    have hm : M.det ≠ 0 := by
      intro h; apply hf; change N.det = 0; rw [cast,h,Int.cast_zero]
    have hs : (1 : ℤ) ≤ M.det ^ 2 := by nlinarith [Int.one_le_abs hm,sq_abs M.det]
    rw [cast]; exact_mod_cast hs
  let S := Finset.univ.map f
  let a (i : I) := Real.exp (t i) • Matrix.vecMulVec (toReal (v i)) (toReal (v i))
  have split : gram v t = (∑ j, a (f j)) + ∑ i ∈ Sᶜ, a i := by
    rw [← Finset.sum_map,Finset.sum_add_sum_compl]
    rfl
  have hb := BoxCovering.posDef_and_det_basis_block (fun j => toReal (v (f j)))
    (fun j => Real.exp (t (f j))) hf (fun _ => Real.exp_pos _)
  have hr := BoxCovering.posSemidef_sum_vecMulVec Sᶜ (fun i => Real.exp (t i))
    (fun i _ => (Real.exp_pos _).le) (fun i => toReal (v i))
  rw [split]
  refine ⟨hb.1.add_posSemidef hr,?_⟩
  have he : Real.exp (∑ j, t (f j)) ≤ ((∑ j, a (f j)) + ∑ i ∈ Sᶜ, a i).det := by
    apply le_trans _ (BoxCovering.det_le_det_add_of_posDef_posSemidef hb.1 hr)
    rw [Real.exp_sum,hb.2]
    exact le_mul_of_one_le_left (Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le) hd
  simpa only [Real.log_exp] using Real.log_le_log (Real.exp_pos _) he

end Zonotope
end CommonFan
