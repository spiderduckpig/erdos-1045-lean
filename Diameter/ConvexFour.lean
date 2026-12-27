module

public import Diameter.ConvexProjection

@[expose] public section

noncomputable section

namespace Erdos1045

namespace FourPoint

private theorem ratio_lt {q r s t u v D : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hs : 0 < s) (ht : 0 < t) (hu : 0 < u) (hv : 0 < v)
    (ha : q ^ 2 * D ≤ (s ^ 2 + q ^ 2) * u ^ 2)
    (hc : r ^ 2 * D ≤ (t ^ 2 + r ^ 2) * v ^ 2)
    (h : (u + v) ^ 2 ≤ D) : q * r < s * t := by
  have hlt : u ^ 2 + v ^ 2 < D := by linarith only [h, mul_pos hu hv]
  have h₁ : q * v < s * u := by
    apply (sq_lt_sq₀ (mul_pos hq hv).le (mul_pos hs hu).le).mp
    linarith only [ha, mul_lt_mul_of_pos_left hlt (pow_pos hq 2)]
  have h₂ : r * u < t * v := by
    apply (sq_lt_sq₀ (mul_pos hr hu).le (mul_pos ht hv).le).mp
    linarith only [hc, mul_lt_mul_of_pos_left hlt (pow_pos hr 2)]
  apply (mul_lt_mul_iff_left₀ (mul_pos hu hv)).mp
  linarith only [mul_lt_mul_of_pos_right h₁ (mul_pos hr hu),
    mul_lt_mul_of_pos_left h₂ (mul_pos hs hu)]

private theorem combined_height {b d e f : ℂ} (hef : ‖f - e‖ ≤ 2) :
    (-orient b d e + -orient d b f) ^ 2 ≤ 4 * ‖d - b‖ ^ 2 := by
  have he : -orient b d e + -orient d b f = planeDet (d - b) (f - e) := by
    simp only [orient, planeDet, Complex.sub_re, Complex.sub_im]
    ring
  rw [he]
  apply (planeDet_sq_le _ _).trans
  have h := pow_le_pow_left₀ (norm_nonneg _) hef 2
  linarith only [mul_le_mul_of_nonneg_left h (sq_nonneg ‖d - b‖)]

/-- The angle products of the two opposite pairs have opposite imaginary parts. -/
private theorem corner_sum (a b c d : ℂ) :
    corner a b d * orient c d b + corner c d b * orient a b d +
    corner b c a * orient d a c + corner d a c * orient b c a = 0 := by
  simp only [corner, planeDot, orient, planeDet, Complex.sub_re, Complex.sub_im]
  ring

private theorem chord_identity (a b c d : ℂ) :
    ‖a - c‖ ^ 2 * ‖b - d‖ ^ 2 - ‖a - b‖ ^ 2 * ‖c - d‖ ^ 2 -
      ‖a - d‖ ^ 2 * ‖b - c‖ ^ 2 =
    2 * (orient a b d * orient c d b - corner a b d * corner c d b) := by
  simp only [corner, planeDot, orient, planeDet, Complex.sq_norm, Complex.normSq_apply,
    Complex.sub_re, Complex.sub_im]
  ring

variable {n : ℕ} {z : Fin n → ℂ}

private theorem corner_lt_of_pos (hf : Feasible z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    {a b c d : Fin n} (hs : 0 < orient (z a) (z b) (z d))
    (ht : 0 < orient (z c) (z d) (z b))
    (hq : 0 < corner (z a) (z b) (z d)) (hr : 0 < corner (z c) (z d) (z b)) :
    corner (z a) (z b) (z d) * corner (z c) (z d) (z b) <
      orient (z a) (z b) (z d) * orient (z c) (z d) (z b) := by
  obtain ⟨e, he⟩ := hp a
  obtain ⟨f, hh⟩ := hp c
  obtain ⟨hu, ha⟩ := partner_projection ((norm_sub_rev _ _).trans he)
    (hf e b) (hf e d) hs hq
  obtain ⟨hv, hc⟩ := partner_projection ((norm_sub_rev _ _).trans hh)
    (hf f d) (hf f b) ht hr
  rw [norm_sub_rev (z b) (z d)] at hc
  exact ratio_lt hq hr hs ht hu hv ha hc (combined_height (hf f e))

private theorem corner_lt (hf : Feasible z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    {a b c d : Fin n} (ha : 0 < orient (z a) (z b) (z d))
    (hb : 0 < orient (z b) (z c) (z a)) (hc : 0 < orient (z c) (z d) (z b))
    (hd : 0 < orient (z d) (z a) (z c)) :
    corner (z a) (z b) (z d) * corner (z c) (z d) (z b) <
      orient (z a) (z b) (z d) * orient (z c) (z d) (z b) := by
  by_contra! h
  have hbd : orient (z b) (z c) (z a) * orient (z d) (z a) (z c) ≤
      corner (z b) (z c) (z a) * corner (z d) (z a) (z c) := by
    have he := chord_identity (z b) (z c) (z d) (z a)
    rw [norm_sub_rev (z c) (z a), norm_sub_rev (z d) (z a),
      norm_sub_rev (z b) (z a)] at he
    linarith only [h, chord_identity (z a) (z b) (z c) (z d), he]
  rcases mul_pos_iff.mp ((mul_pos ha hc).trans_le h) with ⟨h₁,h₂⟩ | ⟨h₁,h₂⟩
  · exact (corner_lt_of_pos hf hp ha hc h₁ h₂).not_ge h
  rcases mul_pos_iff.mp ((mul_pos hb hd).trans_le hbd) with ⟨h₃,h₄⟩ | ⟨h₃,h₄⟩
  · exact (corner_lt_of_pos hf hp hb hd h₃ h₄).not_ge hbd
  · linarith only [corner_sum (z a) (z b) (z c) (z d),
      mul_neg_of_neg_of_pos h₁ hc, mul_neg_of_neg_of_pos h₂ ha,
      mul_neg_of_neg_of_pos h₃ hd, mul_neg_of_neg_of_pos h₄ hb]

/-- Strict squared four-point inequality for sites exposed by diameter disks. -/
theorem sq_lt (hf : Feasible z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    {a b c d : Fin n} (ha : 0 < orient (z a) (z b) (z d))
    (hb : 0 < orient (z b) (z c) (z a)) (hc : 0 < orient (z c) (z d) (z b))
    (hd : 0 < orient (z d) (z a) (z c)) :
    ‖z a - z b‖ ^ 2 * ‖z c - z d‖ ^ 2 + ‖z a - z d‖ ^ 2 * ‖z b - z c‖ ^ 2 <
      ‖z a - z c‖ ^ 2 * ‖z b - z d‖ ^ 2 := by
  linarith only [corner_lt hf hp ha hb hc hd, chord_identity (z a) (z b) (z c) (z d)]

end FourPoint

variable {n : ℕ} {z : Fin n → ℂ}

theorem BoundaryOrder.four_point_sq (ho : BoundaryOrder z)
    (hf : Feasible z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    ‖z a - z b‖ ^ 2 * ‖z c - z d‖ ^ 2 + ‖z a - z d‖ ^ 2 * ‖z b - z c‖ ^ 2 <
      ‖z a - z c‖ ^ 2 * ‖z b - z d‖ ^ 2 :=
  FourPoint.sq_lt hf hp (ho hab (hbc.trans hcd))
    (ho.of_cyclic (Or.inr (Or.inr ⟨hab, hbc⟩)))
    (ho.of_cyclic (Or.inr (Or.inr ⟨hbc, hcd⟩)))
    (ho.of_cyclic (Or.inr (Or.inl ⟨hab.trans hbc, hcd⟩)))

theorem BoundaryOrder.four_point (ho : BoundaryOrder z)
    (hf : Feasible z) (hp : ∀ i, ∃ j, ‖z i - z j‖ = 2)
    {a b c d : Fin n} (hab : a < b) (hbc : b < c) (hcd : c < d) :
    max (‖z a - z b‖ * ‖z c - z d‖) (‖z a - z d‖ * ‖z b - z c‖) <
      ‖z a - z c‖ * ‖z b - z d‖ := by
  have h := ho.four_point_sq hf hp hab hbc hcd
  simp only [← mul_pow] at h
  apply max_lt
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    exact (le_add_of_nonneg_right (sq_nonneg _)).trans_lt h
  · apply (sq_lt_sq₀ (by positivity) (by positivity)).mp
    exact (le_add_of_nonneg_left (sq_nonneg _)).trans_lt h

end Erdos1045
