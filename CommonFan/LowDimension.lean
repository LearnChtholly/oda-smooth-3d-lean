import CommonFan.Polygon2D
noncomputable section
open scoped Pointwise
namespace CommonFan

/-- Theorem 1 in dimension one. -/
theorem oda_interval (a b c d : ℤ) (hab : a ≤ b) (hcd : c ≤ d) :
    ((Set.Icc (a : ℝ) (b : ℝ) + Set.Icc (c : ℝ) (d : ℝ)) ∩ Set.range (Int.cast : ℤ → ℝ)) =
    (Set.Icc (a : ℝ) (b : ℝ) ∩ Set.range (Int.cast : ℤ → ℝ)) +
      (Set.Icc (c : ℝ) (d : ℝ) ∩ Set.range (Int.cast : ℤ → ℝ)) := by
  ext x
  constructor
  · rintro ⟨⟨y,⟨hy,hy'⟩,t,⟨ht,ht'⟩,rfl⟩,z,hz⟩
    have hl : a+c ≤ z := by exact_mod_cast (show (a : ℝ)+c ≤ z by linarith)
    have hu : z ≤ b+d := by exact_mod_cast (show (z : ℝ) ≤ b+d by linarith)
    let p := max a (z-d)
    have hp : a ≤ p ∧ p ≤ b := by unfold p; omega
    have hq : c ≤ z-p ∧ z-p ≤ d := by unfold p; omega
    refine ⟨(p : ℝ),⟨?_,p,rfl⟩,((z-p : ℤ) : ℝ),⟨?_,z-p,rfl⟩,?_⟩
    · rw [Set.mem_Icc]; exact_mod_cast hp
    · rw [Set.mem_Icc]; exact_mod_cast hq
    · push_cast; linarith
  · rintro ⟨_,⟨hp,p,rfl⟩,_,⟨hq,q,rfl⟩,rfl⟩
    exact ⟨⟨_,hp,_,hq,rfl⟩,p+q,Int.cast_add _ _⟩

/-- Literal set-equality form of the Main Theorem:
    `(P + Q) ∩ M = (P ∩ M) + (Q ∩ M)` inside `M_ℝ = Fin 2 → ℝ`. -/
theorem oda_2d_set_eq {F : SmoothFan2D} (P Q : SmoothPolygon2D F) :
    ((P.toSet + Q.toSet) ∩ Set.range (toReal : (Fin 2 → ℤ) → (Fin 2 → ℝ)))
      = (P.toSet ∩ Set.range (toReal : (Fin 2 → ℤ) → (Fin 2 → ℝ)))
        + (Q.toSet ∩ Set.range (toReal : (Fin 2 → ℤ) → (Fin 2 → ℝ))) := by
  ext x
  constructor
  · rintro ⟨⟨xP, hxP, xQ, hxQ, rfl⟩, ⟨z, hz_eq⟩⟩
    have hz_add : toReal z ∈ (P.add Q).toSet := by
      intro i
      rw [hz_eq, pairing_add_right]
      have h1 := hxP i; have h2 := hxQ i
      dsimp [SmoothPolygon2D.add]; push_cast; linarith
    obtain ⟨p, q, hp, hq, hpq⟩ := oda_2d_smooth P Q z (in_iff2.mpr hz_add)
    exact ⟨toReal p, ⟨in_iff2.mp hp, ⟨p, rfl⟩⟩, toReal q, ⟨in_iff2.mp hq, ⟨q, rfl⟩⟩, by dsimp only; rw [← toReal_add, hpq, hz_eq]⟩
  · rintro ⟨_, ⟨hp, ⟨p, rfl⟩⟩, _, ⟨hq, ⟨q, rfl⟩⟩, rfl⟩
    exact ⟨⟨toReal p, hp, toReal q, hq, rfl⟩, ⟨p + q, toReal_add p q⟩⟩

end CommonFan
