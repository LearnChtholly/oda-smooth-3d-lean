/-
  CommonFan/LinkFan.lean
  Constructs the smooth 2D link fan `linkFan` at any ray `i0` of a complete smooth 3D fan `F`
  (including its 2D wall adjacency `adj`), lifts smooth height-`k` polygon sections, and proves
  both `depth_zero_split` and `parallel_ends_split` from the self-contained 2D theorem `oda_2d_smooth`.
-/
import CommonFan.Polygon2D
import CommonFan.Corners

noncomputable section

open scoped BigOperators Matrix

namespace CommonFan

private def otherTwo (j : Fin 3) : Fin 3 × Fin 3 :=
  match j with
  | ⟨0, _⟩ => (1, 2)
  | ⟨1, _⟩ => (0, 2)
  | ⟨2, _⟩ => (0, 1)

private lemma otherTwo_spec (j : Fin 3) :
    j ≠ (otherTwo j).1 ∧ j ≠ (otherTwo j).2 ∧ (otherTwo j).1 ≠ (otherTwo j).2 := by
  fin_cases j <;> simp [otherTwo]

private lemma det_otherTwo_perm (j : Fin 3) :
    |(Matrix.of ![fun c : Fin 3 => if c = j then (1 : ℤ) else 0,
                  fun c : Fin 3 => if c = (otherTwo j).1 then 1 else 0,
                  fun c : Fin 3 => if c = (otherTwo j).2 then 1 else 0]).det| = 1 := by
  fin_cases j <;> simp [otherTwo, Matrix.det_fin_three]

private lemma intPairing_fin2 (a b : ℤ) (v : Fin 2 → ℤ) :
    intPairing ![a, b] v = a * v 0 + b * v 1 := by
  simp [intPairing, Fin.sum_univ_two]

private lemma vec_eq_neg_unimodInv2_col (M : Matrix (Fin 2) (Fin 2) ℤ) (hM : |M.det| = 1)
    (j : Fin 2) (v : Fin 2 → ℤ) (hrow : ∀ a : Fin 2, ∑ b : Fin 2, M a b * v b = if a = j then -1 else 0) :
    v = fun k => -(unimodInv2 M k j) := by
  have hmul := unimodInv2_mul hM
  ext k
  calc v k = ∑ b : Fin 2, (if k = b then (1 : ℤ) else 0) * v b := by simp
    _ = ∑ b : Fin 2, (∑ a : Fin 2, unimodInv2 M k a * M a b) * v b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hkb := congrFun (congrFun hmul k) b
          simpa [Matrix.mul_apply, Matrix.one_apply] using congrArg (· * v b) hkb.symm
    _ = ∑ a : Fin 2, unimodInv2 M k a * (∑ b : Fin 2, M a b * v b) := by
          simp_rw [Finset.sum_mul, Finset.mul_sum, mul_assoc]; rw [Finset.sum_comm]
    _ = ∑ a : Fin 2, unimodInv2 M k a * (if a = j then -1 else 0) :=
          Finset.sum_congr rfl fun a _ => by rw [hrow a]
    _ = -(unimodInv2 M k j) := by simp

/-- Given a ray `i0` of `F` and a witness cone `σ0` containing `i0` (plus a smooth polytope `P`
    on `F`), construct the induced complete smooth 2D link fan `Γ` with 2D wall adjacency `adj`. -/
private def linkFan {F : SmoothFan} (P : SmoothPolytope F) (i0 : F.RayIdx)
    (σ0 : F.ConeIdx) (j0 : Fin 3) (hσ0 : F.coneRays σ0 j0 = i0) : SmoothFan2D :=
  let a0 := (otherTwo j0).1
  let b0 := (otherTwo j0).2
  let e0 := F.edgeStep σ0 j0
  let e1 := F.edgeStep σ0 a0
  let e2 := F.edgeStep σ0 b0
  let ConeIdx2 := { σ : F.ConeIdx // ∃ j : Fin 3, F.coneRays σ j = i0 }
  let RayIdx2 := { r : F.RayIdx // r ≠ i0 ∧ ∃ σ : ConeIdx2, ∃ l : Fin 3, F.coneRays σ.1 l = r }
  let idxOf (σ : ConeIdx2) : Fin 3 := Classical.choose σ.2
  have hidxOf : ∀ σ : ConeIdx2, F.coneRays σ.1 (idxOf σ) = i0 := fun σ => Classical.choose_spec σ.2
  let idx2 (σ : ConeIdx2) (k : Fin 2) : Fin 3 := match k with
    | ⟨0, _⟩ => (otherTwo (idxOf σ)).1
    | ⟨1, _⟩ => (otherTwo (idxOf σ)).2
  have hidx2_ne_i0 : ∀ (σ : ConeIdx2) (k : Fin 2), idx2 σ k ≠ idxOf σ := fun σ k => by
    have hs := otherTwo_spec (idxOf σ)
    fin_cases k
    · exact hs.1.symm
    · exact hs.2.1.symm
  have hidx2_inj : ∀ (σ : ConeIdx2) {k l : Fin 2}, idx2 σ k = idx2 σ l → k = l := fun σ k l h => by
    have hs := otherTwo_spec (idxOf σ)
    fin_cases k <;> fin_cases l <;> first | rfl | exact absurd h hs.2.2 | exact absurd h.symm hs.2.2
  let rayFn : RayIdx2 → (Fin 2 → ℤ) := fun r => ![intPairing (F.ray r.1) e1, intPairing (F.ray r.1) e2]
  let coneRaysFn : ConeIdx2 → Fin 2 → RayIdx2 := fun σ k =>
    ⟨F.coneRays σ.1 (idx2 σ k),
      ⟨fun heq => hidx2_ne_i0 σ k (F.coneRays_injective σ.1 (heq.trans (hidxOf σ).symm)),
       σ, idx2 σ k, rfl⟩⟩
  have hcone_unimod : ∀ σ : ConeIdx2,
      |(Matrix.of (fun j k => rayFn (coneRaysFn σ j) k)).det| = 1 := fun σ => by
    let ji := idxOf σ
    let l1 := (otherTwo ji).1
    let l2 := (otherTwo ji).2
    have hspec := otherTwo_spec ji
    have hspec0 := otherTwo_spec j0
    let R : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of ![F.ray (F.coneRays σ.1 ji), F.ray (F.coneRays σ.1 l1), F.ray (F.coneRays σ.1 l2)]
    let E : Matrix (Fin 3) (Fin 3) ℤ :=
      Matrix.of (fun r c => match c with | ⟨0, _⟩ => e0 r | ⟨1, _⟩ => e1 r | ⟨2, _⟩ => e2 r)
    have hR_det : |R.det| = 1 := by
      let permR : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![
        fun c => if c = ji then 1 else 0,
        fun c => if c = l1 then 1 else 0,
        fun c => if c = l2 then 1 else 0]
      have hmul : R = permR * F.coneMatrix σ.1 := by
        ext r c
        have hfin : (Finset.univ : Finset (Fin 3)) = {ji, l1, l2} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hspec.1 hspec.2.1 hspec.2.2 x
        fin_cases r <;>
        · simp only [Matrix.mul_apply, Matrix.of_apply, R, permR, SmoothFan.coneMatrix,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [hfin, Finset.sum_insert (by simp [l1, l2, hspec.1, hspec.2.1]),
              Finset.sum_insert (by simp [l1, l2, hspec.2.2]), Finset.sum_singleton]
          simp [l1, l2, hspec.1, hspec.1.symm, hspec.2.1, hspec.2.1.symm, hspec.2.2, hspec.2.2.symm]
      have hun : |(F.coneMatrix σ.1).det| = 1 := F.cone_unimod σ.1
      rw [hmul, Matrix.det_mul, abs_mul, det_otherTwo_perm ji, hun, one_mul]
    have hE_det : |E.det| = 1 := by
      let permE : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of ![
        fun c => if c = j0 then 1 else 0,
        fun c => if c = a0 then 1 else 0,
        fun c => if c = b0 then 1 else 0]
      have hmul : Eᵀ = permE * Matrix.of (fun r c => F.edgeStep σ0 r c) := by
        ext r c
        have hfin : (Finset.univ : Finset (Fin 3)) = {j0, a0, b0} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hspec0.1 hspec0.2.1 hspec0.2.2 x
        fin_cases r <;>
        · simp only [Matrix.transpose_apply, Matrix.mul_apply, Matrix.of_apply, E, permE, e0, e1, e2,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
            Matrix.head_cons, Matrix.tail_cons]
          rw [hfin, Finset.sum_insert (by simp [a0, b0, hspec0.1, hspec0.2.1]),
              Finset.sum_insert (by simp [a0, b0, hspec0.2.2]), Finset.sum_singleton]
          simp [a0, b0, hspec0.1, hspec0.1.symm, hspec0.2.1, hspec0.2.1.symm, hspec0.2.2, hspec0.2.2.symm]
      rw [← Matrix.det_transpose, hmul, Matrix.det_mul, abs_mul, det_otherTwo_perm j0,
          F.edgeBasis_unimod σ0, one_mul]
    have hRE00 : (R * E) 0 0 = -1 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, R, E, Matrix.cons_val_zero]
      change intPairing (F.ray (F.coneRays σ.1 ji)) e0 = -1
      rw [hidxOf σ, ← hσ0]; simpa [e0] using F.intPairing_coneRay_edgeStep σ0 j0 j0
    have hRE01 : (R * E) 0 1 = 0 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, R, E, Matrix.cons_val_zero]
      change intPairing (F.ray (F.coneRays σ.1 ji)) e1 = 0
      rw [hidxOf σ, ← hσ0]; simpa [e1, a0, hspec0.1] using F.intPairing_coneRay_edgeStep σ0 j0 a0
    have hRE02 : (R * E) 0 2 = 0 := by
      simp only [Matrix.mul_apply, Matrix.of_apply, R, E, Matrix.cons_val_zero]
      change intPairing (F.ray (F.coneRays σ.1 ji)) e2 = 0
      rw [hidxOf σ, ← hσ0]; simpa [e2, b0, hspec0.2.1] using F.intPairing_coneRay_edgeStep σ0 j0 b0
    have hdet_RE : |(R * E).det| = 1 := by rw [Matrix.det_mul, abs_mul, hR_det, hE_det, one_mul]
    have hdet_eq : (R * E).det = -((Matrix.of (fun (j k : Fin 2) => rayFn (coneRaysFn σ j) k)).det) := by
      rw [Matrix.det_fin_three, Matrix.det_fin_two, hRE00, hRE01, hRE02]
      simp only [Matrix.mul_apply, Matrix.of_apply, R, E, rayFn, coneRaysFn, idx2,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons, intPairing]
      ring
    rw [hdet_eq, abs_neg] at hdet_RE; exact hdet_RE
  let adjFn : ConeIdx2 → Fin 2 → ConeIdx2 := fun σ j =>
    ⟨F.adj σ.1 (idx2 σ j), by
      obtain ⟨m, hm⟩ := F.adj_shares σ.1 (idx2 σ j) (idxOf σ) (hidx2_ne_i0 σ j).symm
      exact ⟨m, hm.trans (hidxOf σ)⟩⟩
  { RayIdx := RayIdx2
    ConeIdx := ConeIdx2
    rayFintype := Subtype.fintype _
    coneFintype := Subtype.fintype _
    rayDecEq := inferInstance
    coneDecEq := inferInstance
    coneNonempty := ⟨⟨σ0, j0, hσ0⟩⟩
    ray := rayFn
    coneRays := coneRaysFn
    cone_unimod := hcone_unimod
    complete := fun w2 => by
      have hspec0 := otherTwo_spec j0
      let w_lift : Fin 3 → ℝ :=
        (-w2 0) • toReal (F.ray (F.coneRays σ0 a0)) + (-w2 1) • toReal (F.ray (F.coneRays σ0 b0))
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
      let σ2 : ConeIdx2 := ⟨σ, hσ_has_i0⟩
      let ji := idxOf σ2
      let l1 := (otherTwo ji).1
      let l2 := (otherTwo ji).2
      have hspec := otherTwo_spec ji
      refine ⟨σ2, ![c l1, c l2], fun k => by fin_cases k <;> simp [hc_nonneg], ?_⟩
      have hpair_W : ∀ k : Fin 2, pairing W (toReal (if k = 0 then e1 else e2)) = w2 k := by
        intro k
        fin_cases k
        · dsimp [W, w_lift]
          simp only [ite_true, pairing_add_left, pairing_smul_left, pairing_toReal]
          have h1 : intPairing (F.ray i0) e1 = 0 := by
            rw [← hσ0]; simpa [e1, a0, hspec0.1] using F.intPairing_coneRay_edgeStep σ0 j0 a0
          have h2 : intPairing (F.ray (F.coneRays σ0 a0)) e1 = -1 := by
            simpa [e1] using F.intPairing_coneRay_edgeStep σ0 a0 a0
          have h3 : intPairing (F.ray (F.coneRays σ0 b0)) e1 = 0 := by
            simpa [e1, a0, b0, hspec0.2.2.symm] using F.intPairing_coneRay_edgeStep σ0 b0 a0
          rw [h1, h2, h3]; norm_num
        · dsimp [W, w_lift]
          simp only [show (1 : Fin 2) ≠ 0 by decide, ite_false, pairing_add_left, pairing_smul_left, pairing_toReal]
          have h1 : intPairing (F.ray i0) e2 = 0 := by
            rw [← hσ0]; simpa [e2, b0, hspec0.2.1] using F.intPairing_coneRay_edgeStep σ0 j0 b0
          have h2 : intPairing (F.ray (F.coneRays σ0 a0)) e2 = 0 := by
            simpa [e2, a0, b0, hspec0.2.2] using F.intPairing_coneRay_edgeStep σ0 a0 b0
          have h3 : intPairing (F.ray (F.coneRays σ0 b0)) e2 = -1 := by
            simpa [e2] using F.intPairing_coneRay_edgeStep σ0 b0 b0
          rw [h1, h2, h3]; norm_num
      ext k
      rw [← hpair_W k, hW_eq, pairing_sum_left]
      have hfin : (Finset.univ : Finset (Fin 3)) = {ji, l1, l2} := by
        ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
        exact fin3_exhaust hspec.1 hspec.2.1 hspec.2.2 x
      rw [hfin, Finset.sum_insert (by simp [l1, l2, hspec.1, hspec.2.1]),
          Finset.sum_insert (by simp [l1, l2, hspec.2.2]), Finset.sum_singleton]
      have hji0 : pairing (toReal (F.ray (F.coneRays σ ji))) (toReal (if k = 0 then e1 else e2)) = 0 := by
        rw [pairing_toReal, hidxOf σ2, ← hσ0]
        fin_cases k
        · have h0 : intPairing (F.ray (F.coneRays σ0 j0)) e1 = 0 := by
            simpa [e1, a0, hspec0.1] using F.intPairing_coneRay_edgeStep σ0 j0 a0
          simp [h0]
        · have h0 : intPairing (F.ray (F.coneRays σ0 j0)) e2 = 0 := by
            simpa [e2, b0, hspec0.2.1] using F.intPairing_coneRay_edgeStep σ0 j0 b0
          simp [h0]
      rw [pairing_smul_left, hji0, mul_zero, zero_add]
      fin_cases k <;>
        simp [Fin.sum_univ_two, toReal, pairing_smul_left, pairing_toReal, σ2, ji, l1, l2, rayFn, coneRaysFn, idx2]
    ray_in_cone := fun r => by
      obtain ⟨σ, l, hl⟩ := r.2.2
      have hspec := otherTwo_spec (idxOf σ)
      rcases fin3_exhaust hspec.1 hspec.2.1 hspec.2.2 l with rfl | rfl | rfl
      · exact (r.2.1 (hl.symm.trans (hidxOf σ))).elim
      · exact ⟨σ, 0, Subtype.ext hl⟩
      · exact ⟨σ, 1, Subtype.ext hl⟩
    adj := adjFn
    adj_shares := fun σ j l hlj => by
      have hij : idx2 σ l ≠ idx2 σ j := fun heq => hlj (hidx2_inj σ heq)
      obtain ⟨m3, hm3⟩ := F.adj_shares σ.1 (idx2 σ j) (idx2 σ l) hij
      have hspec := otherTwo_spec (idxOf (adjFn σ j))
      rcases fin3_exhaust hspec.1 hspec.2.1 hspec.2.2 m3 with hm | hm | hm
      · exfalso
        have heq : F.coneRays σ.1 (idx2 σ l) = F.coneRays σ.1 (idxOf σ) := by
          rw [← hm3, hm, hidxOf (adjFn σ j), hidxOf σ]
        exact hidx2_ne_i0 σ l (F.coneRays_injective σ.1 heq)
      · exact ⟨0, Subtype.ext (by change F.coneRays _ (otherTwo _).1 = _; rw [← hm]; exact hm3)⟩
      · exact ⟨1, Subtype.ext (by change F.coneRays _ (otherTwo _).2 = _; rw [← hm]; exact hm3)⟩
    adj_not_mem := fun σ j m hm => by
      have hval := congrArg Subtype.val hm
      exact F.adj_not_mem σ.1 (idx2 σ j) (idx2 (adjFn σ j) m) hval
    adj_opp_pairing := fun σ j => by
      obtain ⟨opp3, hopp_ne, hopp_pair⟩ := F.adj_opp_pairing σ.1 (idx2 σ j)
      have hspec := otherTwo_spec (idxOf (adjFn σ j))
      have hopp2_ex : ∃ opp2 : Fin 2, idx2 (adjFn σ j) opp2 = opp3 := by
        rcases fin3_exhaust hspec.1 hspec.2.1 hspec.2.2 opp3 with h | h | h
        · exfalso
          exact hopp_ne (idxOf σ) ((hidxOf σ).trans (hidxOf (adjFn σ j)).symm |>.trans (congrArg _ h.symm))
        · exact ⟨0, h.symm⟩
        · exact ⟨1, h.symm⟩
      obtain ⟨opp2, hopp2⟩ := hopp2_ex
      refine ⟨opp2, fun l hl => hopp_ne (idx2 σ l) ((congrArg Subtype.val hl).trans (congrArg _ hopp2)), ?_⟩
      -- Show the 2D edge step equals the 2D projection of `F.edgeStep σ.1 (idx2 σ j)`!
      let v3 : Fin 3 → ℤ := F.edgeStep σ.1 (idx2 σ j)
      let v2 : Fin 2 → ℤ := ![-intPairing (F.ray (F.coneRays σ0 a0)) v3,
                              -intPairing (F.ray (F.coneRays σ0 b0)) v3]
      have hv3_eq : v3 = v2 0 • e1 + v2 1 • e2 := by
        have hexp := F.expand_in_edgeBasis σ0 v3
        have hspec0 := otherTwo_spec j0
        have hfin : (Finset.univ : Finset (Fin 3)) = {j0, a0, b0} := by
          ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
          exact fin3_exhaust hspec0.1 hspec0.2.1 hspec0.2.2 x
        rw [hfin, Finset.sum_insert (by simp [a0, b0, hspec0.1, hspec0.2.1]),
            Finset.sum_insert (by simp [a0, b0, hspec0.2.2]), Finset.sum_singleton] at hexp
        have hv3_0 : intPairing (F.ray (F.coneRays σ0 j0)) v3 = 0 := by
          rw [hσ0, ← hidxOf σ]
          simpa [v3, (hidx2_ne_i0 σ j).symm] using F.intPairing_coneRay_edgeStep σ.1 (idxOf σ) (idx2 σ j)
        rw [hv3_0, neg_zero, zero_smul, zero_add] at hexp
        exact hexp
      have hpair_proj (r3 : Fin 3 → ℤ) : intPairing ![intPairing r3 e1, intPairing r3 e2] v2 = intPairing r3 v3 := by
        rw [hv3_eq, intPairing_add_right, intPairing_smul_right, intPairing_smul_right, intPairing_fin2]
        ring
      let M2 : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of (fun a b => rayFn (coneRaysFn σ a) b)
      have hv2_eq : v2 = fun k => -(unimodInv2 M2 k j) :=
        vec_eq_neg_unimodInv2_col M2 (hcone_unimod σ) j v2 fun a => by
          change intPairing (rayFn (coneRaysFn σ a)) v2 = _
          dsimp only [rayFn, coneRaysFn]
          rw [hpair_proj]
          have := F.intPairing_coneRay_edgeStep σ.1 (idx2 σ a) (idx2 σ j)
          by_cases haj : a = j
          · subst haj; simpa [v3] using this
          · have hne : idx2 σ a ≠ idx2 σ j := fun heq => haj (hidx2_inj σ heq)
            simpa [v3, haj, hne] using this
      change intPairing (rayFn (coneRaysFn (adjFn σ j) opp2)) (fun k => -(unimodInv2 M2 k j)) = 1
      rw [← hv2_eq]
      dsimp only [rayFn, coneRaysFn]
      rw [hpair_proj, hopp2]
      exact hopp_pair }

/-! ### Lifting and projecting height-`k` polygon sections -/

private def liftReal {F : SmoothFan} (L : SmoothPolytope F)
    (σ0 : F.ConeIdx) (j0 : Fin 3) (k : ℤ) (y : Fin 2 → ℝ) : Fin 3 → ℝ :=
  toReal (L.vertex σ0) + (k : ℝ) • toReal (F.edgeStep σ0 j0) +
    y 0 • toReal (F.edgeStep σ0 (otherTwo j0).1) +
    y 1 • toReal (F.edgeStep σ0 (otherTwo j0).2)

private def liftInt {F : SmoothFan} (L : SmoothPolytope F)
    (σ0 : F.ConeIdx) (j0 : Fin 3) (k : ℤ) (y : Fin 2 → ℤ) : Fin 3 → ℤ :=
  L.vertex σ0 + k • F.edgeStep σ0 j0 +
    y 0 • F.edgeStep σ0 (otherTwo j0).1 +
    y 1 • F.edgeStep σ0 (otherTwo j0).2

private lemma toReal_liftInt {F : SmoothFan} (L : SmoothPolytope F)
    (σ0 : F.ConeIdx) (j0 : Fin 3) (k : ℤ) (y : Fin 2 → ℤ) :
    toReal (liftInt L σ0 j0 k y) = liftReal L σ0 j0 k (toReal y) := by
  ext idx; simp [liftInt, liftReal, toReal]

private def projInt {F : SmoothFan} (L : SmoothPolytope F)
    (σ0 : F.ConeIdx) (j0 : Fin 3) (v : Fin 3 → ℤ) : Fin 2 → ℤ :=
  ![-intPairing (F.ray (F.coneRays σ0 (otherTwo j0).1)) (v - L.vertex σ0),
    -intPairing (F.ray (F.coneRays σ0 (otherTwo j0).2)) (v - L.vertex σ0)]

private lemma liftInt_projInt {F : SmoothFan} (L : SmoothPolytope F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 3) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (v : Fin 3 → ℤ) (hht : L.h i0 - intPairing (F.ray i0) v = k) :
    liftInt L σ0 j0 k (projInt L σ0 j0 v) = v := by
  have hspec0 := otherTwo_spec j0
  have hexp := F.expand_in_edgeBasis σ0 (v - L.vertex σ0)
  have hfin : (Finset.univ : Finset (Fin 3)) = {j0, (otherTwo j0).1, (otherTwo j0).2} := by
    ext x; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact fin3_exhaust hspec0.1 hspec0.2.1 hspec0.2.2 x
  rw [hfin, Finset.sum_insert (by simp [hspec0.1, hspec0.2.1]),
      Finset.sum_insert (by simp [hspec0.2.2]), Finset.sum_singleton] at hexp
  have hk : -intPairing (F.ray (F.coneRays σ0 j0)) (v - L.vertex σ0) = k := by
    rw [intPairing_sub_right, L.vertex_tight σ0 j0, hσ0]; omega
  rw [hk] at hexp
  ext idx
  have := congrFun hexp idx
  simp only [liftInt, projInt, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.head_cons] at this ⊢
  linarith

private lemma edge_point_mem {F : SmoothFan} (L : SmoothPolytope F)
    (σ : F.ConeIdx) (j : Fin 3) (k : ℤ) (hk0 : 0 ≤ k) (hkl : k ≤ L.edgeLength σ j) :
    toReal (L.vertex σ + k • F.edgeStep σ j) ∈ L.toSet := by
  rw [← in_iff]
  exact interval (InP.vert L σ) (by rw [← L.vertex_adj_eq σ j]; exact InP.vert L _) hk0 hkl

private def sliceKSmooth {F : SmoothFan} (P L : SmoothPolytope F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 3) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (hk0 : 0 ≤ k) (hk : ∀ σ j, F.coneRays σ j = i0 → k ≤ L.edgeLength σ j)
    (hstrict : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (L.vertex σ + k • F.edgeStep σ j) < L.h r) :
    SmoothPolygon2D (linkFan P i0 σ0 j0 hσ0) where
  h r := L.h r.1 - intPairing (F.ray r.1) (L.vertex σ0) - k * intPairing (F.ray r.1) (F.edgeStep σ0 j0)
  vertex σ := projInt L σ0 j0 (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2))
  vertex_le σ r := by
    let ji := Classical.choose σ.2
    have hji : F.coneRays σ.1 ji = i0 := Classical.choose_spec σ.2
    let vk := L.vertex σ.1 + k • F.edgeStep σ.1 ji
    have hht : L.h i0 - intPairing (F.ray i0) vk = k := by
      have ht := L.vertex_tight σ.1 ji; rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 ji ji; rw [hji] at hs; simp at hs
      dsimp [vk]; rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    have hlift := liftInt_projInt L i0 σ0 j0 hσ0 k vk hht
    have hpair : intPairing ((linkFan P i0 σ0 j0 hσ0).ray r) (projInt L σ0 j0 vk)
        = intPairing (F.ray r.1) vk - intPairing (F.ray r.1) (L.vertex σ0) -
          k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
      have hv : vk - L.vertex σ0 - k • F.edgeStep σ0 j0 =
          (projInt L σ0 j0 vk 0) • F.edgeStep σ0 (otherTwo j0).1 +
          (projInt L σ0 j0 vk 1) • F.edgeStep σ0 (otherTwo j0).2 := by
        conv_lhs => rw [← hlift]
        ext idx; simp [liftInt]; ring
      have hsub : intPairing (F.ray r.1) (vk - L.vertex σ0 - k • F.edgeStep σ0 j0)
          = intPairing (F.ray r.1) vk - intPairing (F.ray r.1) (L.vertex σ0) -
            k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
        rw [intPairing_sub_right, intPairing_sub_right, intPairing_smul_right]
      rw [← hsub, hv, intPairing_add_right, intPairing_smul_right, intPairing_smul_right]
      simp [linkFan, intPairing, Fin.sum_univ_two, mul_comm]
    rw [hpair]
    have hvk_le : intPairing (F.ray r.1) vk ≤ L.h r.1 := by
      have := edge_point_mem L σ.1 ji k hk0 (hk σ.1 ji hji) r.1
      rw [pairing_toReal] at this; exact_mod_cast this
    linarith
  vertex_tight σ k_idx := by
    let ji := Classical.choose σ.2
    have hji : F.coneRays σ.1 ji = i0 := Classical.choose_spec σ.2
    have hspec := otherTwo_spec ji
    let vk := L.vertex σ.1 + k • F.edgeStep σ.1 ji
    have hht : L.h i0 - intPairing (F.ray i0) vk = k := by
      have ht := L.vertex_tight σ.1 ji; rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 ji ji; rw [hji] at hs; simp at hs
      dsimp [vk]; rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    have hlift := liftInt_projInt L i0 σ0 j0 hσ0 k vk hht
    let r := (linkFan P i0 σ0 j0 hσ0).coneRays σ k_idx
    have hpair : intPairing ((linkFan P i0 σ0 j0 hσ0).ray r) (projInt L σ0 j0 vk)
        = intPairing (F.ray r.1) vk - intPairing (F.ray r.1) (L.vertex σ0) -
          k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
      have hv : vk - L.vertex σ0 - k • F.edgeStep σ0 j0 =
          (projInt L σ0 j0 vk 0) • F.edgeStep σ0 (otherTwo j0).1 +
          (projInt L σ0 j0 vk 1) • F.edgeStep σ0 (otherTwo j0).2 := by
        conv_lhs => rw [← hlift]
        ext idx; simp [liftInt]; ring
      have hsub : intPairing (F.ray r.1) (vk - L.vertex σ0 - k • F.edgeStep σ0 j0)
          = intPairing (F.ray r.1) vk - intPairing (F.ray r.1) (L.vertex σ0) -
            k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
        rw [intPairing_sub_right, intPairing_sub_right, intPairing_smul_right]
      rw [← hsub, hv, intPairing_add_right, intPairing_smul_right, intPairing_smul_right]
      simp [linkFan, intPairing, Fin.sum_univ_two, mul_comm]
    rw [hpair]
    dsimp only [r, linkFan]
    fin_cases k_idx
    · change intPairing (F.ray (F.coneRays σ.1 (otherTwo ji).1)) (L.vertex σ.1 + k • F.edgeStep σ.1 ji) - _ - _ = _
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ.1, F.intPairing_coneRay_edgeStep σ.1 _ ji]
      simp [hspec.1.symm, ji]
    · change intPairing (F.ray (F.coneRays σ.1 (otherTwo ji).2)) (L.vertex σ.1 + k • F.edgeStep σ.1 ji) - _ - _ = _
      rw [intPairing_add_right, intPairing_smul_right, L.vertex_tight σ.1, F.intPairing_coneRay_edgeStep σ.1 _ ji]
      simp [hspec.2.1.symm, ji]
  vertex_strict σ r hr := by
    let ji := Classical.choose σ.2
    have hji : F.coneRays σ.1 ji = i0 := Classical.choose_spec σ.2
    have hspec := otherTwo_spec ji
    let vk := L.vertex σ.1 + k • F.edgeStep σ.1 ji
    have hht : L.h i0 - intPairing (F.ray i0) vk = k := by
      have ht := L.vertex_tight σ.1 ji; rw [hji] at ht
      have hs := F.intPairing_coneRay_edgeStep σ.1 ji ji; rw [hji] at hs; simp at hs
      dsimp [vk]; rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
    have hlift := liftInt_projInt L i0 σ0 j0 hσ0 k vk hht
    have hpair : intPairing ((linkFan P i0 σ0 j0 hσ0).ray r) (projInt L σ0 j0 vk)
        = intPairing (F.ray r.1) vk - intPairing (F.ray r.1) (L.vertex σ0) -
          k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
      have hv : vk - L.vertex σ0 - k • F.edgeStep σ0 j0 =
          (projInt L σ0 j0 vk 0) • F.edgeStep σ0 (otherTwo j0).1 +
          (projInt L σ0 j0 vk 1) • F.edgeStep σ0 (otherTwo j0).2 := by
        conv_lhs => rw [← hlift]
        ext idx; simp [liftInt]; ring
      have hsub : intPairing (F.ray r.1) (vk - L.vertex σ0 - k • F.edgeStep σ0 j0)
          = intPairing (F.ray r.1) vk - intPairing (F.ray r.1) (L.vertex σ0) -
            k * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
        rw [intPairing_sub_right, intPairing_sub_right, intPairing_smul_right]
      rw [← hsub, hv, intPairing_add_right, intPairing_smul_right, intPairing_smul_right]
      simp [linkFan, intPairing, Fin.sum_univ_two, mul_comm]
    rw [hpair]
    have hnot_in : ∀ l : Fin 3, F.coneRays σ.1 l ≠ r.1 := by
      intro l hl
      rcases fin3_exhaust hspec.1 hspec.2.1 hspec.2.2 l with rfl | rfl | rfl
      · exact r.2.1 (hl.symm.trans hji)
      · exact hr 0 (Subtype.ext hl)
      · exact hr 1 (Subtype.ext hl)
    have hlink : ∃ τ l l', F.coneRays τ l = r.1 ∧ F.coneRays τ l' = i0 := by
      obtain ⟨τ, l, hl⟩ := r.2.2; obtain ⟨l', hl'⟩ := τ.2; exact ⟨τ.1, l, l', hl, hl'⟩
    linarith [hstrict σ.1 ji hji r.1 hnot_in hlink]

private lemma lift_sliceKSmooth_mem {F : SmoothFan} (P L : SmoothPolytope F)
    (i0 : F.RayIdx) (σ0 : F.ConeIdx) (j0 : Fin 3) (hσ0 : F.coneRays σ0 j0 = i0)
    (k : ℤ) (hk0 : 0 ≤ k) (hk : ∀ σ j, F.coneRays σ j = i0 → k ≤ L.edgeLength σ j)
    (hstrict : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (L.vertex σ + k • F.edgeStep σ j) < L.h r)
    {y : Fin 2 → ℝ} (hy : y ∈ (sliceKSmooth P L i0 σ0 j0 hσ0 k hk0 hk hstrict).toSet) :
    liftReal L σ0 j0 k y ∈ L.toSet := by
  have hy_hull := (sliceKSmooth P L i0 σ0 j0 hσ0 k hk0 hk hstrict).subset_convexHull_vertices hy
  obtain ⟨lam, hlam0, hlam1, hy_eq⟩ := mem_convexHull_range_iff_exists_weights _ hy_hull
  have hlift_eq : liftReal L σ0 j0 k y
      = ∑ σ : (linkFan P i0 σ0 j0 hσ0).ConeIdx,
          lam σ • toReal (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) := by
    rw [← hy_eq]
    have hvert : ∀ σ : (linkFan P i0 σ0 j0 hσ0).ConeIdx,
        liftReal L σ0 j0 k (toReal ((sliceKSmooth P L i0 σ0 j0 hσ0 k hk0 hk hstrict).vertex σ))
          = toReal (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) := by
      intro σ
      have hji := Classical.choose_spec σ.2
      have hht : L.h i0 - intPairing (F.ray i0) (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) = k := by
        have ht := L.vertex_tight σ.1 (Classical.choose σ.2); rw [hji] at ht
        have hs := F.intPairing_coneRay_edgeStep σ.1 (Classical.choose σ.2) (Classical.choose σ.2)
        rw [hji] at hs; simp at hs
        rw [intPairing_add_right, intPairing_smul_right, ht, hs]; ring
      dsimp only [sliceKSmooth]
      rw [← toReal_liftInt, liftInt_projInt L i0 σ0 j0 hσ0 k _ hht]
    calc liftReal L σ0 j0 k (∑ σ, lam σ • toReal ((sliceKSmooth P L i0 σ0 j0 hσ0 k hk0 hk hstrict).vertex σ))
        = ∑ σ, lam σ • liftReal L σ0 j0 k (toReal ((sliceKSmooth P L i0 σ0 j0 hσ0 k hk0 hk hstrict).vertex σ)) := by
            ext idx
            simp only [liftReal, Finset.sum_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
              mul_add, Finset.sum_mul, Finset.sum_add_distrib]
            have h1 : (∑ σ, lam σ * (toReal (L.vertex σ0) idx)) = toReal (L.vertex σ0) idx := by
              rw [← Finset.sum_mul, hlam1, one_mul]
            have h2 : (∑ σ, lam σ * ((k : ℝ) * toReal (F.edgeStep σ0 j0) idx))
                = (k : ℝ) * toReal (F.edgeStep σ0 j0) idx := by
              rw [← Finset.sum_mul, hlam1, one_mul]
            rw [h1, h2]; simp_rw [mul_assoc]
      _ = ∑ σ, lam σ • toReal (L.vertex σ.1 + k • F.edgeStep σ.1 (Classical.choose σ.2)) :=
            Finset.sum_congr rfl fun σ _ => by rw [hvert σ]
  rw [hlift_eq]
  exact L.convex_toSet.sum_mem (fun σ _ => hlam0 σ) hlam1
    (fun σ _ => edge_point_mem L σ.1 (Classical.choose σ.2) k hk0 (hk σ.1 _ (Classical.choose_spec σ.2)))

/-- Splitting along two smooth height sections `kP` (of `P`) and `kQ` (of `Q`) on the link fan of `i0`. -/
theorem smooth_slab_split {F : SmoothFan} (P Q : SmoothPolytope F)
    (i0 : F.RayIdx) (z : Z) (hz : InP (P.add Q) z)
    (kP kQ : ℤ) (hkP0 : 0 ≤ kP) (hkQ0 : 0 ≤ kQ)
    (hkP : ∀ σ j, F.coneRays σ j = i0 → kP ≤ P.edgeLength σ j)
    (hkQ : ∀ σ j, F.coneRays σ j = i0 → kQ ≤ Q.edgeLength σ j)
    (hstrictP : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (P.vertex σ + kP • F.edgeStep σ j) < P.h r)
    (hstrictQ : ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
        (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
        intPairing (F.ray r) (Q.vertex σ + kQ • F.edgeStep σ j) < Q.h r)
    (hd : D (P.add Q) i0 z = kP + kQ) :
    Split P Q z := by
  obtain ⟨σ0, j0, hσ0⟩ := F.ray_in_cone i0
  let Γ := linkFan P i0 σ0 j0 hσ0
  let A := sliceKSmooth P P i0 σ0 j0 hσ0 kP hkP0 hkP hstrictP
  let B := sliceKSmooth P Q i0 σ0 j0 hσ0 kQ hkQ0 hkQ hstrictQ
  let z2 : Fin 2 → ℤ := projInt (P.add Q) σ0 j0 z
  have hlift_z : liftInt (P.add Q) σ0 j0 (kP + kQ) z2 = z :=
    liftInt_projInt (P.add Q) i0 σ0 j0 hσ0 (kP + kQ) z hd
  have hz2 : InP2 (A.add B) z2 := by
    intro r
    have hdiff : z - P.vertex σ0 - Q.vertex σ0 - (kP + kQ) • F.edgeStep σ0 j0
        = z2 0 • F.edgeStep σ0 (otherTwo j0).1 + z2 1 • F.edgeStep σ0 (otherTwo j0).2 := by
      have := hlift_z; dsimp [liftInt, SmoothPolytope.add] at this
      ext idx; have hidx := congrFun this idx
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hidx ⊢; linarith
    have hpair : intPairing (Γ.ray r) z2
        = intPairing (F.ray r.1) z - intPairing (F.ray r.1) (P.vertex σ0)
          - intPairing (F.ray r.1) (Q.vertex σ0) - (kP + kQ) * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
      have h1 : intPairing (F.ray r.1) (z - P.vertex σ0 - Q.vertex σ0 - (kP + kQ) • F.edgeStep σ0 j0)
          = intPairing (F.ray r.1) z - intPairing (F.ray r.1) (P.vertex σ0)
            - intPairing (F.ray r.1) (Q.vertex σ0) - (kP + kQ) * intPairing (F.ray r.1) (F.edgeStep σ0 j0) := by
        rw [intPairing_sub_right, intPairing_sub_right, intPairing_sub_right, intPairing_smul_right]
      rw [← h1, hdiff, intPairing_add_right, intPairing_smul_right, intPairing_smul_right]
      simp [Γ, linkFan, intPairing, Fin.sum_univ_two, mul_comm]
    have hzr : 0 ≤ P.h r.1 + Q.h r.1 - intPairing (F.ray r.1) z := hz r.1
    dsimp [D2, SmoothPolygon2D.add, A, B, sliceKSmooth]
    rw [hpair]; linarith
  obtain ⟨a2, b2, ha2, hb2, hab2⟩ := oda_2d_smooth A B z2 hz2
  let p := liftInt P σ0 j0 kP a2
  let q := liftInt Q σ0 j0 kQ b2
  refine ⟨p, q, ?_, ?_, ?_⟩
  · rw [in_iff, toReal_liftInt]
    exact lift_sliceKSmooth_mem P P i0 σ0 j0 hσ0 kP hkP0 hkP hstrictP (in_iff2.mp ha2)
  · rw [in_iff, toReal_liftInt]
    exact lift_sliceKSmooth_mem P Q i0 σ0 j0 hσ0 kQ hkQ0 hkQ hstrictQ (in_iff2.mp hb2)
  · rw [← hlift_z]
    ext idx
    have h0 := congrFun hab2 0; have h1 := congrFun hab2 1
    simp only [p, q, liftInt, SmoothPolytope.add, Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h0 h1 ⊢
    rw [← h0, ← h1]; ring

/-- **Depth 0 reduction**: if `z` lies on a facet `i0` of `P + Q`, reduce to `oda_2d_smooth` on `linkFan`. -/
theorem depth_zero_split {F : SmoothFan} (P Q : SmoothPolytope F)
    (i0 : F.RayIdx) (z : Z) (hz : InP (P.add Q) z) (hd : D (P.add Q) i0 z = 0) :
    Split P Q z :=
  smooth_slab_split P Q i0 z hz 0 0 le_rfl le_rfl
    (fun σ j _ => by linarith [P.edgeLength_pos σ j])
    (fun σ j _ => by linarith [Q.edgeLength_pos σ j])
    (fun σ _ _ r hr _ => by simpa using P.vertex_strict σ r hr)
    (fun σ _ _ r hr _ => by simpa using Q.vertex_strict σ r hr)
    (by simpa using hd)

/-- **Parallel-ends reduction**: if `F` has opposite rays `i0, i1` (`F.ray i1 = -F.ray i0`)
    and every maximal cone contains `i0` or `i1`, then every `z ∈ (P + Q) ∩ ℤ^3` splits via `oda_2d_smooth`. -/
theorem parallel_ends_split {F : SmoothFan} (P Q : SmoothPolytope F)
    (i0 i1 : F.RayIdx) (hopp : F.ray i1 = -F.ray i0)
    (hcov : ∀ σ : F.ConeIdx, (∃ j : Fin 3, F.coneRays σ j = i0) ∨ (∃ j : Fin 3, F.coneRays σ j = i1))
    (z : Z) (hz : InP (P.add Q) z) : Split P Q z := by
  have hi0_ne_i1 : i0 ≠ i1 := by
    intro h; subst h
    have h0 : F.ray i0 = 0 := by ext k; have hk := congrFun hopp k; simp at hk ⊢; omega
    have hp := F.ray_primitive i0
    unfold IsPrimitive3 at hp; rw [h0] at hp; simp at hp
  have h_no_both : ∀ σ : F.ConeIdx, ∀ j l : Fin 3,
      F.coneRays σ j = i0 → F.coneRays σ l = i1 → False := by
    intro σ j l hj hl
    have hjl : j ≠ l := fun e => by subst e; exact hi0_ne_i1 (hj.symm.trans hl)
    have hdet0 : (F.coneMatrix σ).det = 0 := by
      rw [Matrix.det_fin_three]
      match j, l with
      | 0, 0 | 1, 1 | 2, 2 => exact absurd rfl hjl
      | 0, 1 => simp [SmoothFan.coneMatrix, hj, hl, hopp]; ring
      | 0, 2 => simp [SmoothFan.coneMatrix, hj, hl, hopp]; ring
      | 1, 0 => simp [SmoothFan.coneMatrix, hj, hl, hopp]; ring
      | 1, 2 => simp [SmoothFan.coneMatrix, hj, hl, hopp]; ring
      | 2, 0 => simp [SmoothFan.coneMatrix, hj, hl, hopp]; ring
      | 2, 1 => simp [SmoothFan.coneMatrix, hj, hl, hopp]; ring
    have hun : |(F.coneMatrix σ).det| = 1 := F.cone_unimod σ
    rw [hdet0] at hun; norm_num at hun
  have h_edge_eq : ∀ (L : SmoothPolytope F) (σ : F.ConeIdx) (j : Fin 3),
      F.coneRays σ j = i0 → L.edgeLength σ j = L.h i0 + L.h i1 := by
    intro L σ j hj
    have hadj_no0 : ∀ m : Fin 3, F.coneRays (F.adj σ j) m ≠ i0 := fun m => by
      rw [← hj]; exact F.adj_not_mem σ j m
    obtain ⟨m, hm⟩ : ∃ m : Fin 3, F.coneRays (F.adj σ j) m = i1 := by
      rcases hcov (F.adj σ j) with ⟨m, hm⟩ | h1
      · exact absurd hm (hadj_no0 m)
      · exact h1
    have ht1 : intPairing (F.ray i1) (L.vertex (F.adj σ j)) = L.h i1 := by
      rw [← hm]; exact L.vertex_tight (F.adj σ j) m
    have ht0 : intPairing (F.ray i0) (L.vertex (F.adj σ j)) = -L.h i1 := by
      rw [hopp] at ht1
      have hneg : intPairing (-F.ray i0) (L.vertex (F.adj σ j))
          = -intPairing (F.ray i0) (L.vertex (F.adj σ j)) := by
        simp [intPairing, Finset.sum_neg_distrib]
      linarith
    dsimp [SmoothPolytope.edgeLength]; rw [hj, ht0]; ring
  let H_P : ℤ := P.h i0 + P.h i1
  let H_Q : ℤ := Q.h i0 + Q.h i1
  have hHP_pos : 1 ≤ H_P := by
    obtain ⟨σ, j, hj⟩ := F.ray_in_cone i0
    have := P.edgeLength_pos σ j; rwa [h_edge_eq P σ j hj] at this
  have hHQ_pos : 1 ≤ H_Q := by
    obtain ⟨σ, j, hj⟩ := F.ray_in_cone i0
    have := Q.edgeLength_pos σ j; rwa [h_edge_eq Q σ j hj] at this
  let X : ℤ := D (P.add Q) i0 z
  have hX0 : 0 ≤ X := hz i0
  have hXle : X ≤ H_P + H_Q := by
    have h1 := hz i1
    dsimp [D, SmoothPolytope.add] at h1
    rw [hopp] at h1
    have hneg : intPairing (-F.ray i0) z = -intPairing (F.ray i0) z := by
      simp [intPairing, Finset.sum_neg_distrib]
    rw [hneg] at h1
    dsimp [X, D, SmoothPolytope.add, H_P, H_Q]; omega
  let kP : ℤ := min X H_P
  let kQ : ℤ := X - kP
  have hkP0 : 0 ≤ kP := le_min hX0 (by omega)
  have hkP_le : kP ≤ H_P := min_le_right _ _
  have hkQ0 : 0 ≤ kQ := by dsimp [kQ, kP]; omega
  have hkQ_le : kQ ≤ H_Q := by dsimp [kQ, kP]; omega
  have hstrict_L : ∀ (L : SmoothPolytope F) (k : ℤ), 0 ≤ k → k ≤ L.h i0 + L.h i1 →
      ∀ σ j, F.coneRays σ j = i0 → ∀ r : F.RayIdx, (∀ l, F.coneRays σ l ≠ r) →
      (∃ τ l l', F.coneRays τ l = r ∧ F.coneRays τ l' = i0) →
      intPairing (F.ray r) (L.vertex σ + k • F.edgeStep σ j) < L.h r := by
    intro L k hk0 hkle σ j hj r hr_not ⟨τ, l, l', hl, hl'⟩
    have hr_ne_i1 : r ≠ i1 := fun h => by subst h; exact h_no_both τ l' l hl' hl
    have hr_not_adj : ∀ m : Fin 3, F.coneRays (F.adj σ j) m ≠ r := by
      intro m hm
      have hspec := otherTwo_spec j
      obtain ⟨m1, hm1⟩ := F.adj_shares σ j (otherTwo j).1 hspec.1.symm
      obtain ⟨m2, hm2⟩ := F.adj_shares σ j (otherTwo j).2 hspec.2.1.symm
      have hadj_no0 : ∀ m' : Fin 3, F.coneRays (F.adj σ j) m' ≠ i0 := fun m' => by
        rw [← hj]; exact F.adj_not_mem σ j m'
      obtain ⟨m3, hm3⟩ : ∃ m3 : Fin 3, F.coneRays (F.adj σ j) m3 = i1 := by
        rcases hcov (F.adj σ j) with ⟨m', hm'⟩ | h1
        · exact absurd hm' (hadj_no0 m')
        · exact h1
      have hm12 : m1 ≠ m2 := fun e => by
        subst e; exact hspec.2.2 (F.coneRays_injective σ (hm1.symm.trans hm2))
      have hm13 : m1 ≠ m3 := fun e => by
        subst e; exact h_no_both σ j (otherTwo j).1 hj (hm1.symm.trans hm3)
      have hm23 : m2 ≠ m3 := fun e => by
        subst e; exact h_no_both σ j (otherTwo j).2 hj (hm2.symm.trans hm3)
      rcases fin3_exhaust hm12 hm13 hm23 m with rfl | rfl | rfl
      · exact hr_not (otherTwo j).1 (hm1.symm.trans hm)
      · exact hr_not (otherTwo j).2 (hm2.symm.trans hm)
      · exact hr_ne_i1 (hm.symm.trans hm3)
    have hlt1 : intPairing (F.ray r) (L.vertex σ) < L.h r := L.vertex_strict σ r hr_not
    have hlt2 : intPairing (F.ray r) (L.vertex (F.adj σ j)) < L.h r := L.vertex_strict (F.adj σ j) r hr_not_adj
    have hlen : L.edgeLength σ j = L.h i0 + L.h i1 := h_edge_eq L σ j hj
    have hpos : 1 ≤ L.h i0 + L.h i1 := by have := L.edgeLength_pos σ j; omega
    have hadj_eq : intPairing (F.ray r) (L.vertex (F.adj σ j))
        = intPairing (F.ray r) (L.vertex σ) + (L.h i0 + L.h i1) * intPairing (F.ray r) (F.edgeStep σ j) := by
      rw [L.vertex_adj_eq σ j, hlen, intPairing_add_right, intPairing_smul_right]
    rw [intPairing_add_right, intPairing_smul_right]
    nlinarith
  exact smooth_slab_split P Q i0 z hz kP kQ hkP0 hkQ0
    (fun σ j hj => by rw [h_edge_eq P σ j hj]; exact hkP_le)
    (fun σ j hj => by rw [h_edge_eq Q σ j hj]; exact hkQ_le)
    (hstrict_L P kP hkP0 hkP_le)
    (hstrict_L Q kQ hkQ0 hkQ_le)
    (by dsimp [kQ, X]; ring)

end CommonFan
