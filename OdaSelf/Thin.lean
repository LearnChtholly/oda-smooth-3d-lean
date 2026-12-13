/-
  OdaSelf/Thin.lean
  Width-1 facet elimination: if either factor `P` or `Q` (in fact any smooth polytope `L`
  on the same fan `F`) fails to reach height `≥ 2` above some facet `r` (`¬ Reaches L r`),
  then `Split P Q z` holds directly via `simplex`, `Triangle.zero`, or `parallel_ends_split`.
-/
import OdaSelf.Roof
import OdaSelf.Cube
import OdaSelf.LinkFan

noncomputable section

open scoped BigOperators

namespace OdaSelf

/-- If a smooth polytope `L` on fan `F` does not reach height `≥ 2` on some ray `r`,
    then every `z ∈ (P + Q) ∩ ℤ^3` decomposes in `(P ∩ ℤ^3) + (Q ∩ ℤ^3)`. -/
theorem thin_facet {F : SmoothFan} (P Q L : SmoothPolytope F) (z : Z)
    (hz : InP (P.add Q) z) (r : F.RayIdx) (hn : ¬ Reaches L r) : Split P Q z := by
  obtain ⟨σ, k, hσ⟩ := F.ray_in_cone r
  obtain ⟨C, hCs, hCk⟩ := frame σ k
  have hCr : C.r C.k = r := by rw [← hσ]; dsimp [Chart.r]; rw [hCs, hCk]
  rw [← hCr] at hn
  obtain ⟨u, g⟩ := C.wall C.k
  have hH1 : C.H L = 1 := C.thin_H hn
  have h_coord_01 : ∀ {i j : Fin 3}, C.k ≠ i → C.k ≠ j → i ≠ j →
      E F u (C.e i) = 0 ∨ E F u (C.e i) = 1 := by
    intro i j hki hkj hij
    obtain ⟨m, hm⟩ := g.next hki hkj hij
    have hhi := Chart.thin_step hn (F.adj C.s C.k) m
    have hlo := InP.step L (F.adj C.s C.k) m (C.r C.k)
    rw [L.vertex_adj_eq, hm] at hhi hlo
    have he : E F (C.r C.k) (C.e i) = 0 := by simp [E, Chart.r, Chart.e, F.intPairing_coneRay_edgeStep, hki]
    have hf : E F (C.r C.k) (C.e C.k) = -1 := by simp [E, Chart.r, Chart.e, F.intPairing_coneRay_edgeStep]
    have hx : E F (C.r C.k) (C.e i - E F u (C.e i) • C.e C.k) =
        E F (C.r C.k) (C.e i) - E F u (C.e i) * E F (C.r C.k) (C.e C.k) := by
      unfold E; rw [intPairing_sub_right, intPairing_smul_right]
    erw [D_add, hx, D_add, E_mul, he, hf,
      show D L (C.r C.k) (L.vertex C.s) = 0 from D_tight _ _ _,
      show L.edgeLength C.s C.k = 1 from hH1] at hhi hlo
    omega
  have h_wall : ∀ {i : Fin 3}, E F u (C.e i) = 1 → C.Wall i u := by
    intro i hi
    have ht : D L u (L.vertex C.s + F.edgeStep C.s i) = 0 := by
      rw [D_add, g.size]
      change C.H L - E F u (C.e i) = 0
      omega
    exact C.wall_of_tight i g.fresh (step_tight ht) hi
  rcases h_coord_01 C.ka C.kb C.ab with ha0 | ha1 <;>
  rcases h_coord_01 C.kb C.ka C.ab.symm with hb0 | hb1
  · -- `(0, 0)`: `F.ray u = -F.ray (C.r C.k)` and every cone contains `C.r C.k` or `u`!
    have hopp : F.ray u = -F.ray (C.r C.k) := by
      have hzero : ∀ m : Fin 3, intPairing (F.ray u + F.ray (C.r C.k)) (C.e m) = 0 := by
        intro m
        have hadd : intPairing (F.ray u + F.ray (C.r C.k)) (C.e m)
            = E F u (C.e m) + E F (C.r C.k) (C.e m) := by
          simp [E, intPairing, add_mul, Finset.sum_add_distrib]
        rw [hadd]
        rcases fin3_exhaust C.ka C.kb C.ab m with rfl | rfl | rfl
        · have : E F (C.r C.k) (C.e C.k) = -1 := by simp [E, Chart.r, Chart.e, F.intPairing_coneRay_edgeStep]
          rw [g.unit, this]; ring
        · have : E F (C.r C.k) (C.e C.a) = 0 := by simp [E, Chart.r, Chart.e, F.intPairing_coneRay_edgeStep, C.ka]
          rw [ha0, this]; ring
        · have : E F (C.r C.k) (C.e C.b) = 0 := by simp [E, Chart.r, Chart.e, F.intPairing_coneRay_edgeStep, C.kb]
          rw [hb0, this]; ring
      ext idx
      have hexp := F.expand_in_edgeBasis C.s (Pi.single idx (1 : ℤ))
      have hp : intPairing (F.ray u + F.ray (C.r C.k)) (Pi.single idx 1) = 0 := by
        conv_lhs => rw [hexp]
        rw [Fin.sum_univ_three, intPairing_add_right, intPairing_add_right,
          intPairing_smul_right, intPairing_smul_right, intPairing_smul_right]
        change _ * intPairing _ (C.e 0) + _ * intPairing _ (C.e 1) + _ * intPairing _ (C.e 2) = 0
        rw [hzero 0, hzero 1, hzero 2]; ring
      have h1 : intPairing (F.ray u + F.ray (C.r C.k)) (Pi.single idx 1)
          = F.ray u idx + F.ray (C.r C.k) idx := by
        simp [intPairing, Pi.single_apply]
      rw [h1] at hp
      simp only [Pi.neg_apply]; omega
    have hsum1 : L.h (C.r C.k) + L.h u = 1 := by
      have h1 : D L (C.r C.k) (L.vertex C.s) = 0 := D_tight _ _ _
      have h2 : D L u (L.vertex C.s) = 1 := (g.size L).trans hH1
      unfold D at h1 h2
      rw [hopp] at h2
      have hneg : intPairing (-F.ray (C.r C.k)) (L.vertex C.s)
          = -intPairing (F.ray (C.r C.k)) (L.vertex C.s) := by
        simp [intPairing, Finset.sum_neg_distrib]
      linarith
    have hcov : ∀ τ : F.ConeIdx, (∃ l : Fin 3, F.coneRays τ l = C.r C.k) ∨ (∃ l : Fin 3, F.coneRays τ l = u) := by
      intro τ
      have hd1 : 0 ≤ D L (C.r C.k) (L.vertex τ) := InP.vert L τ (C.r C.k)
      have hd2 : 0 ≤ D L u (L.vertex τ) := InP.vert L τ u
      have hds : D L (C.r C.k) (L.vertex τ) + D L u (L.vertex τ) = 1 := by
        unfold D; rw [hopp]
        have hneg : intPairing (-F.ray (C.r C.k)) (L.vertex τ)
            = -intPairing (F.ray (C.r C.k)) (L.vertex τ) := by
          simp [intPairing, Finset.sum_neg_distrib]
        linarith
      rcases (show D L (C.r C.k) (L.vertex τ) = 0 ∨ D L u (L.vertex τ) = 0 by omega) with h0 | h0
      · left; by_contra hno; push Not at hno
        exact (sub_pos.mpr (L.vertex_strict τ (C.r C.k) hno)).ne' h0
      · right; by_contra hno; push Not at hno
        exact (sub_pos.mpr (L.vertex_strict τ u hno)).ne' h0
    exact parallel_ends_split P Q (C.r C.k) u hopp hcov z hz
  · -- `(0, 1)`: facet `C.r C.a` is a unit triangle with `slope u = 0`!
    let C' : Chart F := ⟨C.s, C.a, C.k, C.b, C.ka.symm, C.ab, C.kb⟩
    have hw_b := h_wall hb1
    have htri : C'.Triangle u := ⟨⟨g.atEnd, g.fresh, g.unit⟩, ⟨hw_b.atEnd, hw_b.fresh, hw_b.unit⟩⟩
    exact htri.zero (L := L) hH1 (by unfold Chart.slope; change -E F u (C.e C.a) = 0; omega) hz
  · -- `(1, 0)`: facet `C.r C.b` is a unit triangle with `slope u = 0`!
    let C' : Chart F := ⟨C.s, C.b, C.k, C.a, C.kb.symm, C.ab.symm, C.ka⟩
    have hw_a := h_wall ha1
    have htri : C'.Triangle u := ⟨⟨g.atEnd, g.fresh, g.unit⟩, ⟨hw_a.atEnd, hw_a.fresh, hw_a.unit⟩⟩
    exact htri.zero (L := L) hH1 (by unfold Chart.slope; change -E F u (C.e C.b) = 0; omega) hz
  · -- `(1, 1)`: simplex!
    have htri : C.Triangle u := ⟨h_wall ha1, h_wall hb1⟩
    exact Chart.simplex htri g hz

end OdaSelf
