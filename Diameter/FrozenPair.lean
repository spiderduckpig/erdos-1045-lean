module

public import Diameter.Defs
public import Diameter.FrozenPenalty

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

variable {X : ℂ} {x : ℝ}

/-- Pairing eliminates the terms of odd parity before the absolute value is taken. -/
theorem paired_linear (hx : ‖X‖ ≤ x) (hx' : x < 1) (Z V : ℂ) :
    ((Z + V) / (1 + X)).re + ((Z - V) / (1 - X)).re ≤
      2 * Z.re - 2 * (X * V).re +
      2 / (1 - x ^ 2) * (‖X‖ ^ 2 * ‖Z‖ + x * (‖X‖ ^ 2 * ‖V‖)) := by
  have h₁ := one_add_ne_zero (hx.trans_lt hx')
  have h₂ : 1 - X ≠ 0 := by
    simpa [sub_eq_add_neg] using one_add_ne_zero (z := -X) (by simpa using hx.trans_lt hx')
  have h₀ := (norm_nonneg _).trans hx
  have hs : 0 < 1 - x ^ 2 := by nlinarith
  have h₃ : 1 - x ^ 2 ≤ ‖1 - X ^ 2‖ := by
    have hm := norm_add_one_lower (-(X ^ 2))
    rw [norm_neg, norm_pow, ← sub_eq_add_neg] at hm
    exact (sub_le_sub le_rfl (pow_le_pow_left₀ (norm_nonneg _) hx 2)).trans hm
  let E := X ^ 2 * (Z - X * V) / (1 - X ^ 2)
  have he : (Z + V) / (1 + X) + (Z - V) / (1 - X) =
      2 * (Z - X * V) + 2 * E := by
    unfold E
    rw [show 1 - X ^ 2 = (1 + X) * (1 - X) by ring]
    field_simp
    ring
  have he' := congrArg Complex.re he
  simp only [two_mul, Complex.add_re, Complex.sub_re] at he'
  have hb : E.re ≤ ‖X‖ ^ 2 * (‖Z‖ + x * ‖V‖) / (1 - x ^ 2) := by
    apply (Complex.re_le_norm _).trans
    unfold E
    rw [norm_div, norm_mul, norm_pow]
    apply div_le_div₀ (by positivity) _ hs h₃
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    apply (norm_sub_le _ _).trans
    rw [norm_mul]
    gcongr
  have hp : 2 / (1 - x ^ 2) * (‖X‖ ^ 2 * ‖Z‖ + x * (‖X‖ ^ 2 * ‖V‖)) =
      2 * (‖X‖ ^ 2 * (‖Z‖ + x * ‖V‖) / (1 - x ^ 2)) := by ring
  rw [hp]
  linarith only [he', hb]

namespace Row

variable {r : Row}

/-- Uniform bounds on one chord before the logarithm is expanded. -/
structure Admits (r : Row) (X Y : ℂ) : Prop where
  forced : ‖X‖ ≤ r.x
  free : ‖Y‖ ≤ r.rad
  distinct : 1 + X + Y ≠ 0
  upper : ‖1 + X + Y‖ ≤ 1.8
  angle : |(1 + X + Y).arg| ≤ 0.27

def pairUpper (r : Row) (X Z V : ℂ) : ℝ :=
  -(X ^ 2).re + ‖X‖ ^ 4 / 2 + 2 * Z.re - 2 * (X * V).re +
    2 / (1 - r.x ^ 2) * (‖X‖ ^ 2 * ‖Z‖ + r.x * (‖X‖ ^ 2 * ‖V‖)) -
    r.ell * (Z.re ^ 2 + V.re ^ 2) + r.kap * (Z.im ^ 2 + V.im ^ 2)

theorem Valid.pair (hr : r.Valid) {Z V : ℂ} (h : r.Admits X (Z + V))
    (h' : r.Admits (-X) (Z - V)) :
    2 * Real.log ‖1 + X + (Z + V)‖ + 2 * Real.log ‖1 - X + (Z - V)‖ ≤
      2 * r.pairUpper X Z V := by
  have h₁ := hr.chord h.forced h.free h.distinct h.upper h.angle
  have h₂ := hr.chord h'.forced h'.free h'.distinct h'.upper h'.angle
  rw [← sub_eq_add_neg] at h₂
  simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h₁ h₂
  unfold pairUpper
  linarith only [h₁, h₂, paired_log (h.forced.trans_lt hr.x_lt),
    paired_linear h.forced hr.x_lt Z V]

end Row

end Erdos1045.Frozen
