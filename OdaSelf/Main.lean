/-
  OdaSelf/Main.lean
  100% self-contained (zero external axioms!) proof of Oda's conjecture for full-dimensional
  smooth lattice 3-polytopes sharing the same smooth normal fan:

  1. `oda_equal_smooth_normal_fan`:
     For any two full-dimensional lattice 3-polytopes `P, Q` with the same smooth normal fan `F`,
     `(P + Q) ∩ ℤ^3 = (P ∩ ℤ^3) + (Q ∩ ℤ^3)`.
  2. `oda_equal_smooth_normal_fan_set_eq`:
     Literal Minkowski sum set-equality `(P + Q) ∩ M = (P ∩ M) + (Q ∩ M)` inside `ℝ^3`.
  3. `oda_equal_smooth_normal_fan_list` & `cayley_polytope_idp`:
     Iteration to arbitrary finite sums and the integer decomposition property (IDP) of the
     Cayley polytope `conv((P × {0}) ∪ (Q × {1}))`.

  Axiom footprint: ONLY Lean's standard axioms `[propext, Classical.choice, Quot.sound]`.
  (No Ogata 2012, no HNPS 2008!)
-/
import OdaSelf.Defs
import OdaSelf.LocalCriterion
import OdaSelf.BoxCovering
import OdaSelf.Corners
import OdaSelf.Shear
import OdaSelf.Chart
import OdaSelf.Triangle
import OdaSelf.Elementary
import OdaSelf.Roof
import OdaSelf.Levels
import OdaSelf.Cube
import OdaSelf.Polygon2D
import OdaSelf.LinkFan
import OdaSelf.Thin

noncomputable section

open scoped BigOperators Matrix Pointwise

namespace OdaSelf

private lemma fin3_cases (i : Fin 3) : i = 0 ∨ i = 1 ∨ i = 2 := by
  match i with
  | 0 => exact Or.inl rfl
  | 1 => exact Or.inr (Or.inl rfl)
  | 2 => exact Or.inr (Or.inr rfl)

private lemma sum_three_perm {k a b : Fin 3} (hka : k ≠ a) (hkb : k ≠ b) (hab : a ≠ b)
    (f : Fin 3 → ℤ) : f k + f a + f b = f 0 + f 1 + f 2 := by
  rcases fin3_cases k with rfl | rfl | rfl <;>
  rcases fin3_cases a with rfl | rfl | rfl <;>
  rcases fin3_cases b with rfl | rfl | rfl <;>
  first | exact absurd rfl hka | exact absurd rfl hkb | exact absurd rfl hab | ring

private lemma cone_box_or_split {F : SmoothFan} (P Q : SmoothPolytope F) (z : Z)
    (hz : InP (P.add Q) z)
    (hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z)
    (hreachP : ∀ r : F.RayIdx, Reaches P r)
    (hreachQ : ∀ r : F.RayIdx, Reaches Q r)
    (σ : F.ConeIdx) :
    Split P Q z ∨
    ∃ v : Fin 3 → Fin 3 → ℤ,
      |(Matrix.of (fun j c => v j c)).det| = 1 ∧
      (∀ b ∈ latticeBox v, toReal (P.vertex σ) + b ∈ P.toSet) ∧
      (∀ b ∈ latticeBox v, toReal (Q.vertex σ) + b ∈ Q.toSet) ∧
      (∀ j : Fin 3, -intPairing (F.ray (F.coneRays σ j)) (boxDiag v) ≤ D (P.add Q) (F.coneRays σ j) z) := by
  -- Helper A: an incident non-square corner yields a unit triangle, which either splits directly
  -- (negative/zero slope or shallow depth) or produces a matching sheared box!
  have from_not_square : ∀ (L : SmoothPolytope F), ¬ Squares L σ →
      Split P Q z ∨
      ∃ v : Fin 3 → Fin 3 → ℤ,
        |(Matrix.of (fun j c => v j c)).det| = 1 ∧
        (∀ b ∈ latticeBox v, toReal (P.vertex σ) + b ∈ P.toSet) ∧
        (∀ b ∈ latticeBox v, toReal (Q.vertex σ) + b ∈ Q.toSet) ∧
        (∀ j : Fin 3, -intPairing (F.ray (F.coneRays σ j)) (boxDiag v) ≤ D (P.add Q) (F.coneRays σ j) z) := by
    intro L hns
    unfold Squares at hns; push Not at hns
    obtain ⟨a, b, hab, hnot⟩ := hns
    obtain ⟨k, hka, hkb⟩ : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
      fin_cases a <;> fin_cases b <;> try contradiction
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨2, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
      · exact ⟨1, by decide, by decide⟩
      · exact ⟨0, by decide, by decide⟩
    let C : Chart F := ⟨σ, k, a, b, hka, hkb, hab⟩
    rcases ordinary_corner_or_unit_triangle L σ k a b hka hkb hab with hmem | ⟨hℓa, _, w, hwa, hwb, hw_ne, hw_ea, hw_eb⟩
    · exact (hnot (in_iff.mpr hmem)).elim
    · have htri : C.Triangle w := ⟨⟨hwa, hw_ne, hw_ea⟩, ⟨hwb, hw_ne, hw_eb⟩⟩
      by_cases hneg : C.slope w < 0
      · exact Or.inl (htri.negative (L := L) hℓa hneg hz)
      · by_cases hzero : C.slope w = 0
        · exact Or.inl (htri.zero (L := L) hℓa hzero hz)
        · have hsl : 1 ≤ C.slope w := by omega
          by_cases hsh : D (P.add Q) (C.r C.k) z ≤ 1
          · exact Or.inl (htri.shallow hz hsh)
          · have h2 : 2 ≤ D (P.add Q) (C.r C.k) z := by omega
            obtain ⟨v, hdet, hP, hQ, hdiag⟩ :=
              matching_box_of_unit_triangle P Q σ k a b hka hkb hab w hwa hwb hw_ne hw_ea hw_eb
                (hreachP (F.coneRays σ k)) (hreachQ (F.coneRays σ k)) hsl
            refine Or.inr ⟨v, hdet, hP, hQ, fun j => ?_⟩
            have hj := hdiag j
            by_cases hjk : j = k
            · subst hjk; simp only [ite_true] at hj; exact hj.trans h2
            · simp only [ite_eq_right hjk] at hj; exact hj.trans (hpos (F.coneRays σ j))
  -- Helper B: all 2D faces contain `(1,1)` yet `(1,1,1) ∉ L` forces `obstructed` → `Split P Q z`!
  have from_not_cube : ∀ (L : SmoothPolytope F), Squares L σ → (∀ r, Reaches L r) →
      ¬ InP L (L.vertex σ + F.edgeStep σ 0 + F.edgeStep σ 1 + F.edgeStep σ 2) → Split P Q z := by
    intro L hsq hreach hnot
    unfold InP at hnot; push Not at hnot
    obtain ⟨u, hu⟩ := hnot
    have hu_lt : D L u (L.vertex σ) < E F u (F.edgeStep σ 0) + E F u (F.edgeStep σ 1) + E F u (F.edgeStep σ 2) := by
      simp only [D_add] at hu; omega
    have hpos_u : ∀ i : Fin 3, 1 ≤ E F u (F.edgeStep σ i) := by
      intro i
      match i with
      | 0 => have h := hsq 1 2 (by decide) u; simp only [D_add] at h; omega
      | 1 => have h := hsq 0 2 (by decide) u; simp only [D_add] at h; omega
      | 2 => have h := hsq 0 1 (by decide) u; simp only [D_add] at h; omega
    obtain ⟨k, _, hmax⟩ :=
      Finset.univ.exists_max_image (fun i : Fin 3 => E F u (F.edgeStep σ i)) Finset.univ_nonempty
    obtain ⟨C, hCs, hCk⟩ := frame σ k
    have hsq' : Squares L C.s := by rw [hCs]; exact hsq
    have hpos' : ∀ i : Fin 3, 1 ≤ E F u (C.e i) := fun i => by dsimp [Chart.e]; rw [hCs]; exact hpos_u i
    have hpeak : ∀ i : Fin 3, E F u (C.e i) ≤ E F u (C.e C.k) := fun i => by
      dsimp [Chart.e]; rw [hCs, hCk]; exact hmax i (Finset.mem_univ i)
    have hcut : D L u (L.vertex C.s) < E F u (C.e C.k) + E F u (C.e C.a) + E F u (C.e C.b) := by
      dsimp [Chart.e]; rw [hCs]
      rw [sum_three_perm C.ka C.kb C.ab (fun i => E F u (F.edgeStep σ i))]
      exact hu_lt
    exact Chart.obstructed C hsq' (fun i => hreach (C.r i)) u hpos' hpeak hcut hz
  by_cases hsqP : Squares P σ
  · by_cases hsqQ : Squares Q σ
    · by_cases h111P : InP P (P.vertex σ + F.edgeStep σ 0 + F.edgeStep σ 1 + F.edgeStep σ 2)
      · by_cases h111Q : InP Q (Q.vertex σ + F.edgeStep σ 0 + F.edgeStep σ 1 + F.edgeStep σ 2)
        · -- Both `P` and `Q` contain the unit cube `[0, e_0] + [0, e_1] + [0, e_2]`!
          let v : Fin 3 → Fin 3 → ℤ := F.edgeStep σ
          have hbox (L : SmoothPolytope F) (hsq : Squares L σ)
              (h111 : InP L (L.vertex σ + F.edgeStep σ 0 + F.edgeStep σ 1 + F.edgeStep σ 2)) :
              ∀ b ∈ latticeBox v, toReal (L.vertex σ) + b ∈ L.toSet :=
            translate_latticeBox_subset_of_corners L.convex_toSet (toReal (L.vertex σ)) v
              (L.vertex_mem σ)
              (by simpa [v, toReal_add] using L.first_step_mem σ 0)
              (by simpa [v, toReal_add] using L.first_step_mem σ 1)
              (by simpa [v, toReal_add] using L.first_step_mem σ 2)
              (by simpa [v, toReal_add, add_assoc] using in_iff.mp (hsq 0 1 (by decide)))
              (by simpa [v, toReal_add, add_assoc] using in_iff.mp (hsq 0 2 (by decide)))
              (by simpa [v, toReal_add, add_assoc] using in_iff.mp (hsq 1 2 (by decide)))
              (by simpa [v, toReal_add, add_assoc] using in_iff.mp h111)
          refine Or.inr ⟨v, F.edgeBasis_unimod σ, hbox P hsqP h111P, hbox Q hsqQ h111Q, fun j => ?_⟩
          have hdiag : -intPairing (F.ray (F.coneRays σ j)) (boxDiag v) = 1 := by
            simp only [boxDiag, v, Fin.sum_univ_three, intPairing_add_right, F.intPairing_coneRay_edgeStep]
            fin_cases j <;> norm_num
          rw [hdiag]; exact hpos (F.coneRays σ j)
        · exact Or.inl (from_not_cube Q hsqQ hreachQ h111Q)
      · exact Or.inl (from_not_cube P hsqP hreachP h111P)
    · exact from_not_square Q hsqQ
  · exact from_not_square P hsqP

/-- **Main Theorem (Self-Contained, Zero External Axioms)**:
    Let `P, Q ⊂ ℝ^3` be full-dimensional lattice 3-polytopes with the same smooth normal fan `F`.
    Then `(P + Q) ∩ ℤ^3 = (P ∩ ℤ^3) + (Q ∩ ℤ^3)`. -/
theorem oda_equal_smooth_normal_fan {F : SmoothFan} (P Q : SmoothPolytope F)
    (z : Fin 3 → ℤ) (hz : toReal z ∈ (P.add Q).toSet) :
    ∃ p q : Fin 3 → ℤ, toReal p ∈ P.toSet ∧ toReal q ∈ Q.toSet ∧ p + q = z := by
  suffices hsp : Split P Q z by
    obtain ⟨p, q, hp, hq, hpq⟩ := hsp
    exact ⟨p, q, in_iff.mp hp, in_iff.mp hq, hpq⟩
  have hz' : InP (P.add Q) z := in_iff.mpr hz
  -- 1. Depth 0: some facet slack of `z` is zero → reduce to self-contained 2D theorem on `linkFan`.
  by_cases h0 : ∃ r : F.RayIdx, D (P.add Q) r z = 0
  · obtain ⟨r, hr⟩ := h0
    exact depth_zero_split P Q r z hz' hr
  · push Not at h0
    have hpos : ∀ r : F.RayIdx, 1 ≤ D (P.add Q) r z := fun r => by have := hz' r; have := h0 r; omega
    -- 2. Width-1 facet in `P` or `Q` → simplex, zero-slope prism, or parallel ends!
    by_cases hreachP : ∀ r : F.RayIdx, Reaches P r
    · by_cases hreachQ : ∀ r : F.RayIdx, Reaches Q r
      · -- 3. Every cone either splits directly or supplies a matching unimodular box!
        by_cases hdirect : Split P Q z
        · exact hdirect
        · have hall : ∀ σ : F.ConeIdx,
              ∃ v : Fin 3 → Fin 3 → ℤ,
                |(Matrix.of (fun j c => v j c)).det| = 1 ∧
                (∀ b ∈ latticeBox v, toReal (P.vertex σ) + b ∈ P.toSet) ∧
                (∀ b ∈ latticeBox v, toReal (Q.vertex σ) + b ∈ Q.toSet) ∧
                (∀ j : Fin 3, -intPairing (F.ray (F.coneRays σ j)) (boxDiag v)
                  ≤ D (P.add Q) (F.coneRays σ j) z) := fun σ =>
            (cone_box_or_split P Q z hz' hpos hreachP hreachQ σ).resolve_left hdirect
          choose v hv_det hv_P hv_Q hv_diag using hall
          have hdepth : ∀ σ (j : Fin 3),
              -pairing (toReal (F.ray (F.coneRays σ j))) (toReal (boxDiag (v σ)))
                ≤ slack P Q (F.coneRays σ j) (toReal z) := by
            intro σ j
            rw [pairing_toReal, slack, pairing_toReal]
            have h1 : (-(intPairing (F.ray (F.coneRays σ j)) (boxDiag (v σ)) : ℝ))
                ≤ (D (P.add Q) (F.coneRays σ j) z : ℝ) := by exact_mod_cast hv_diag σ j
            dsimp [D, SmoothPolytope.add] at h1
            push_cast at h1; linarith
          obtain ⟨lam, hlam0, hlam1, hsub⟩ :=
            local_criterion_box_average_subset P Q (toReal z) v hv_P hv_Q hdepth
          have hbasis : ∀ σ : F.ConeIdx, (Matrix.of (fun k l => (v σ k l : ℝ))).det ≠ 0 := by
            intro σ hd0
            let M_int : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of (fun k l => v σ k l)
            have hcast : (Matrix.of (fun k l => (v σ k l : ℝ))).det = (M_int.det : ℝ) := by
              have hm : Matrix.of (fun k l => (v σ k l : ℝ)) = M_int.map (Int.cast : ℤ → ℝ) := by
                ext k l; rfl
              rw [hm]; simpa using ((Int.castRingHom ℝ).map_det M_int).symm
            rw [hcast] at hd0
            have hz0 : M_int.det = 0 := by exact_mod_cast hd0
            have h1 : |M_int.det| = 1 := hv_det σ
            rw [hz0] at h1; norm_num at h1
          let shift : Fin 3 → ℝ := ∑ σ : F.ConeIdx, lam σ • toReal (P.vertex σ)
          obtain ⟨m, b, hb, hcov⟩ := box_average_covers v hbasis lam hlam0 hlam1 (0 - shift)
          have hfib := hsub b hb
          have hpt : (∑ σ : F.ConeIdx, lam σ • (toReal (P.vertex σ) + b σ)) = toReal (-m) := by
            have hsplit : (∑ σ : F.ConeIdx, lam σ • (toReal (P.vertex σ) + b σ))
                = shift + ∑ σ : F.ConeIdx, lam σ • b σ := by
              dsimp [shift]; rw [← Finset.sum_add_distrib]
              exact Finset.sum_congr rfl fun σ _ => smul_add _ _ _
            rw [hsplit]; ext k
            have hk := congrFun hcov k
            simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply, toReal_neg, Pi.neg_apply] at hk ⊢
            linarith
          rw [hpt] at hfib
          refine ⟨-m, z - (-m), in_iff.mpr hfib.1, ?_, by abel⟩
          rw [in_iff, toReal_sub]; exact hfib.2
      · push Not at hreachQ
        obtain ⟨r, hr⟩ := hreachQ
        exact thin_facet P Q Q z hz' r hr
    · push Not at hreachP
      obtain ⟨r, hr⟩ := hreachP
      exact thin_facet P Q P z hz' r hr

/-- Literal set-equality form of the Main Theorem:
    `(P + Q) ∩ M = (P ∩ M) + (Q ∩ M)` inside `M_ℝ = Fin 3 → ℝ`. -/
theorem oda_equal_smooth_normal_fan_set_eq {F : SmoothFan} (P Q : SmoothPolytope F) :
    ((P.toSet + Q.toSet) ∩ Set.range (toReal : (Fin 3 → ℤ) → (Fin 3 → ℝ)))
      = (P.toSet ∩ Set.range (toReal : (Fin 3 → ℤ) → (Fin 3 → ℝ)))
        + (Q.toSet ∩ Set.range (toReal : (Fin 3 → ℤ) → (Fin 3 → ℝ))) := by
  ext x
  constructor
  · rintro ⟨⟨xP, hxP, xQ, hxQ, rfl⟩, ⟨z, hz_eq⟩⟩
    have hz_add : toReal z ∈ (P.add Q).toSet := by
      intro i
      rw [hz_eq, pairing_add_right]
      have h1 := hxP i; have h2 := hxQ i
      dsimp [SmoothPolytope.add]; push_cast; linarith
    obtain ⟨p, q, hp, hq, hpq⟩ := oda_equal_smooth_normal_fan P Q z hz_add
    exact ⟨toReal p, ⟨hp, ⟨p, rfl⟩⟩, toReal q, ⟨hq, ⟨q, rfl⟩⟩, by dsimp only; rw [← toReal_add, hpq, hz_eq]⟩
  · rintro ⟨_, ⟨hp, ⟨p, rfl⟩⟩, _, ⟨hq, ⟨q, rfl⟩⟩, rfl⟩
    exact ⟨⟨toReal p, hp, toReal q, hq, rfl⟩, ⟨p + q, toReal_add p q⟩⟩

/-- Sum of a nonempty list of smooth polytopes sharing the same fan `F`. -/
def sumPoly {F : SmoothFan} : ∀ {n : ℕ}, (Fin (n + 1) → SmoothPolytope F) → SmoothPolytope F
  | 0, Ps => Ps 0
  | _ + 1, Ps => (Ps 0).add (sumPoly (fun i => Ps i.succ))

/-- Iteration to any finite list:
    `(P_0 + ⋯ + P_n) ∩ ℤ^3 = (P_0 ∩ ℤ^3) + ⋯ + (P_n ∩ ℤ^3)`. -/
theorem oda_equal_smooth_normal_fan_list {F : SmoothFan} :
    ∀ {n : ℕ} (Ps : Fin (n + 1) → SmoothPolytope F) (z : Fin 3 → ℤ),
      toReal z ∈ (sumPoly Ps).toSet →
      ∃ pts : Fin (n + 1) → (Fin 3 → ℤ),
        (∀ k, toReal (pts k) ∈ (Ps k).toSet) ∧ (∑ k : Fin (n + 1), pts k) = z
  | 0, Ps, z, hz => ⟨fun _ => z, fun k => by fin_cases k; exact hz, by simp⟩
  | n + 1, Ps, z, hz => by
      obtain ⟨p0, z_rest, hp0, hz_rest, hsum0⟩ :=
        oda_equal_smooth_normal_fan (Ps 0) (sumPoly (fun i => Ps i.succ)) z hz
      obtain ⟨pts_rest, hpts_mem, hpts_sum⟩ :=
        oda_equal_smooth_normal_fan_list (fun i => Ps i.succ) z_rest hz_rest
      refine ⟨Fin.cons p0 pts_rest, ?_, ?_⟩
      · intro k; refine Fin.cases (by simpa using hp0) (fun i => by simpa using hpts_mem i) k
      · rw [Fin.sum_univ_succ]; simp only [Fin.cons_zero, Fin.cons_succ]; rw [hpts_sum, hsum0]

/-- Cayley Polytope IDP:
    For any `k ≥ 1`, any `r ∈ {0, ..., k}`, and any `z ∈ ((k - r) P + r Q) ∩ ℤ^3`,
    `(z, r)` is a sum of `k - r` lattice points in `P × {0}` and `r` lattice points in `Q × {1}`. -/
theorem cayley_polytope_idp {F : SmoothFan} (P Q : SmoothPolytope F)
    (k r : ℕ) (hk : 1 ≤ k) (hr : r ≤ k) (z : Fin 3 → ℤ)
    (hz : ∀ i : F.RayIdx, intPairing (F.ray i) z ≤ ((k - r : ℕ) : ℤ) * P.h i + (r : ℤ) * Q.h i) :
    ∃ (pts : Fin k → (Fin 3 → ℤ)) (bits : Fin k → Fin 2),
      (∑ j : Fin k, (if bits j = 0 then (0 : ℕ) else 1)) = r ∧
      (∀ j : Fin k, if bits j = 0 then toReal (pts j) ∈ P.toSet else toReal (pts j) ∈ Q.toSet) ∧
      (∑ j : Fin k, pts j) = z := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  let Ps : Fin (m + 1) → SmoothPolytope F := fun j => if j.1 < r then Q else P
  have hsum_h : ∀ (n : ℕ) (G : Fin (n + 1) → SmoothPolytope F) (i : F.RayIdx),
      (sumPoly G).h i = ∑ j : Fin (n + 1), (G j).h i := by
    intro n; induction n with
    | zero => intro G i; simp [sumPoly]
    | succ n ih =>
        intro G i; simp only [sumPoly, SmoothPolytope.add]; rw [ih]
        exact (Fin.sum_univ_succ (fun j => (G j).h i)).symm
  have hcard_lt : (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < r)).card = r := by
    have hbij : (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < r))
        = Finset.image (fun t : Fin r => (⟨t.1, by omega⟩ : Fin (m + 1))) Finset.univ := by
      ext j; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun hj => ⟨⟨j.1, hj⟩, Fin.ext rfl⟩, fun ⟨t, ht⟩ => ht ▸ t.2⟩
    rw [hbij, Finset.card_image_of_injective _ (fun a b h => Fin.ext (by simpa using congrArg Fin.val h))]
    simp
  have hcard_ge : (Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 < r)).card = m + 1 - r := by
    have htot := Finset.sum_filter_add_sum_filter_not (Finset.univ : Finset (Fin (m + 1)))
      (fun j : Fin (m + 1) => j.1 < r) (f := fun _ => (1 : ℕ))
    simp only [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_univ, Fintype.card_fin] at htot
    omega
  have hPs_h : ∀ i : F.RayIdx,
      (sumPoly Ps).h i = ((m + 1 - r : ℕ) : ℤ) * P.h i + (r : ℤ) * Q.h i := by
    intro i; rw [hsum_h, ← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin (m + 1) => j.1 < r)]
    have h1 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < r), (Ps j).h i) = (r : ℤ) * Q.h i := by
      have h_eq : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => j.1 < r), (Ps j).h i = Q.h i :=
        fun j hj => by simp [Ps, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl h_eq, Finset.sum_const, hcard_lt, nsmul_eq_mul]
    have h2 : (∑ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 < r), (Ps j).h i) =
        ((m + 1 - r : ℕ) : ℤ) * P.h i := by
      have h_eq : ∀ j ∈ Finset.univ.filter (fun j : Fin (m + 1) => ¬ j.1 < r), (Ps j).h i = P.h i :=
        fun j hj => by simp [Ps, (Finset.mem_filter.mp hj).2]
      rw [Finset.sum_congr rfl h_eq, Finset.sum_const, hcard_ge, nsmul_eq_mul]
    rw [h1, h2]; ring
  have hz_mem : toReal z ∈ (sumPoly Ps).toSet := fun i => by
    rw [pairing_toReal, hPs_h i]; exact_mod_cast hz i
  obtain ⟨pts, hpts_mem, hpts_sum⟩ := oda_equal_smooth_normal_fan_list Ps z hz_mem
  let bits : Fin (m + 1) → Fin 2 := fun j => if j.1 < r then 1 else 0
  refine ⟨pts, bits, ?_, ?_, hpts_sum⟩
  · have hsum_bits : (∑ j : Fin (m + 1), if bits j = 0 then (0 : ℕ) else 1)
        = (Finset.univ.filter (fun j : Fin (m + 1) => j.1 < r)).card := by
      rw [Finset.card_filter]
      exact Finset.sum_congr rfl fun j _ => by by_cases hj : j.1 < r <;> simp [bits, hj]
    rw [hsum_bits, hcard_lt]
  · intro j
    by_cases hj : j.1 < r
    · simp only [bits, ite_eq_left hj, show (1 : Fin 2) ≠ 0 by decide, ite_false]
      simpa [Ps, hj] using hpts_mem j
    · simp only [bits, ite_eq_right hj, ite_true]
      simpa [Ps, hj] using hpts_mem j

end OdaSelf
