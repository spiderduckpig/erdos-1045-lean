module

public import Diameter.Defs
public import Diameter.BoxSupport
public import Diameter.BoxPhase
import Diameter.BuildAfterConvexLowGuard

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real Word

theorem cutoff_lower : 0.38268 ≤ cutoff := by
  have hp : 0 ≤ cutoff := cos_nonneg_of_mem_Icc
    ⟨by linarith [pi_pos], by linarith [pi_pos]⟩
  have ht : √2 ≤ 1.41422 := by
    nlinarith [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num)]
  have hc := cos_two_mul (3 * π / 8)
  rw [show 2 * (3 * π / 8) = π - π / 4 by ring, cos_pi_sub, cos_pi_div_four] at hc
  unfold cutoff at *
  nlinarith

theorem projected_lower {x y : ℝ} (h : x ^ 2 + y ^ 2 = 1)
    (hl : cutoff ≤ x) (hu : x ≤ 0.86) : 1.3065 ≤ x + |y| := by
  have h₁ := cutoff_lower.trans hl
  have h₂ : (1.3065 - x) ^ 2 ≤ |y| ^ 2 := by
    rw [sq_abs]
    nlinarith [mul_nonneg (sub_nonneg.mpr h₁) (sub_nonneg.mpr hu)]
  nlinarith [abs_nonneg y]

variable {m : ℕ} [NeZero m]

theorem support_force {R p t x y L : ℝ} (hr : 0 ≤ R) (hp : 0 ≤ p)
    (h₀ : J m p 0 - zeta m L < R * (p * 0.86))
    (h₁ : J m p p - zeta m L < R * (p * 1.3065))
    (h : x ^ 2 + y ^ 2 = 1) (hx : cutoff ≤ x)
    (ht : ∀ q : ℝ, R * (p * x + q * y) - t ≤ J m p q) :
    -zeta m L < t := by
  by_cases hu : 0.86 ≤ x
  · have hc := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hu hp) hr
    linarith only [h₀, ht 0, hc]
  have hc := mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (projected_lower h hx (le_of_not_ge hu)) hp) hr
  rcases le_total 0 y with hy|hy
  · rw [abs_of_nonneg hy] at hc
    linarith only [h₁, ht p, hc]
  · rw [abs_of_nonpos hy] at hc
    have he := ht (-p)
    rw [J_neg] at he
    linarith only [h₁, he, hc]

theorem gain_zeta (L : ℝ) :
    4 * ((2 * m : ℕ) : ℝ) * amplitude (2 * m) * zeta m L =
      16 * amplitude (2 * m) ^ 2 * kernel (2 * m) 0 - L := by
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (2 * m)
  have ha := amplitude_pos (n := 2 * m) (by have := NeZero.pos m; omega)
  unfold zeta
  field_simp
  ring

/-- A uniform bound on single flips and two dual support evaluations suffice
to locate all three transitions up to the open arcs. -/
theorem located_of_support {s : Fin (2 * m) → Bool} (hs : Anti s) {L p : ℝ}
    (hf : ∀ i, ((2 * m : ℕ) : ℝ) ^ 2 * (score (switch s i) - score s) ≤ L)
    (hp : 0 ≤ p)
    (h₀ : J m p 0 - zeta m L < √(power (field s) 3) * (p * 0.86))
    (h₁ : J m p p - zeta m L < √(power (field s) 3) * (p * 1.3065)) :
    Located s := by
  obtain ⟨θ, ht⟩ := support (field_sign s)
  have hn : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by exact_mod_cast NeZero.pos (2 * m)
  have ha := amplitude_pos (n := 2 * m) (by have := NeZero.pos m; omega)
  have hw : 0 < 4 * ((2 * m : ℕ) : ℝ) * amplitude (2 * m) := by positivity
  refine Aligned.located ⟨θ, fun i => ?_⟩
  have he := hf i
  rw [switch_gain hs] at he
  have hc := cos_sq_add_sin_sq (θ + wave (2 * m) 3 i.val)
  constructor
  · intro hx
    have hh := support_force (sqrt_nonneg _) hp h₀ h₁ hc hx
      (t := T (field s) i) (fun q => (le_abs_self _).trans (ht i p q))
    by_contra h
    rw [show field s i = -amplitude (2 * m) by simp [field, h]] at he
    linarith only [he, gain_zeta (m := m) L, mul_lt_mul_of_pos_left hh hw]
  · intro hx
    have hh := support_force (sqrt_nonneg _) hp h₀ h₁
      (x := -cos (θ + wave (2 * m) 3 i.val)) (y := -sin (θ + wave (2 * m) 3 i.val))
      (t := -T (field s) i) (by simp) (by linarith) (by
        intro q
        linarith only [(neg_le_abs _).trans (ht i p q)])
    by_contra h
    rw [show field s i = amplitude (2 * m) by simp [field, h]] at he
    linarith only [he, gain_zeta (m := m) L, mul_lt_mul_of_pos_left hh hw]

end Erdos1045.Box
