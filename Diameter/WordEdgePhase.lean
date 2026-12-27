module

public import Diameter.IntervalChordTurn

/-!
# The two endpoint descriptions of a directed chord

Writing a turn as twice its half-angle gives a formula from either
endpoint. The absolute argument estimates hold for principal arguments,
even if the intermediate sum would cross the branch cut.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word

open Real
open scoped ComplexConjugate

def cis (a : ℝ) : ℂ := Complex.exp ((a : ℂ) * Complex.I)

theorem cis_add (a b : ℝ) : cis (a + b) = cis a * cis b := by
  rw [cis, cis, cis, Complex.ofReal_add, add_mul, Complex.exp_add]

theorem cis_neg (a : ℝ) : cis (-a) = (cis a)⁻¹ := by
  rw [cis, cis, Complex.ofReal_neg, neg_mul, Complex.exp_neg]

theorem cis_ne_zero (a : ℝ) : cis a ≠ 0 := Complex.exp_ne_zero _

theorem cis_arg {x : ℂ} (hx : ‖x‖ = 1) : cis x.arg = x := by
  simpa only [cis, hx, Complex.ofReal_one, one_mul] using Complex.norm_mul_exp_arg_mul_I x

theorem abs_arg_cis (a : ℝ) : |(cis a).arg| ≤ |a| := by
  apply Secant.abs_of_cosine (abs_nonneg _) (Complex.abs_arg_le_pi _)
  have hc := Complex.norm_mul_cos_arg (cis a)
  rw [cis, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.exp_ofReal_mul_I_re] at hc
  rw [cos_abs, cis, hc]

theorem turn_diff {x y : ℂ} {a : ℝ} (h : y = x * (cis a * cis a)) :
    y - x = 2 * (sin a : ℂ) * Complex.I * x * cis a ∧
    y - x = 2 * (sin a : ℂ) * Complex.I * y * cis (-a) := by
  have he : 2 * (sin a : ℂ) * Complex.I = cis a - (cis a)⁻¹ := by
    rw [Complex.ofReal_sin, Complex.two_sin, neg_mul, Complex.exp_neg,
      mul_assoc _ Complex.I Complex.I, Complex.I_mul_I, mul_neg_one, neg_sub, cis]
  rw [h, he, cis_neg]
  have ha := cis_ne_zero a
  constructor <;> field_simp

theorem turn_of_chord {x y : ℂ} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1)
    (hs : 0 ≤ (y * conj x).im) (b : ℝ) (hb : ‖y - x‖ / 2 = b) :
    y - x = 2 * (b : ℂ) * Complex.I * x * cis (arcsin b) ∧
    y - x = 2 * (b : ℂ) * Complex.I * y * cis (-arcsin b) := by
  have ht := GridAngle.unit_turn hx hy hs
  rw [hb, two_mul] at ht
  have h : y = x * (cis (arcsin b) * cis (arcsin b)) := by
    rw [← cis_add, ht, cis_arg (by rw [norm_mul, Complex.norm_conj, hx, hy, one_mul]),
      mul_left_comm, Complex.mul_conj', hx]
    simp
  have h1 := norm_sub_le y x
  have h2 := norm_nonneg (y - x)
  have hh := turn_diff h
  rw [sin_arcsin (by linarith) (by linarith)] at hh
  exact hh

/-- Bound the ratio of two chords by the rotation of their endpoint
and the difference between their signed half-angles. -/
theorem arg_of_turns {x u : ℂ} {a b r s : ℝ}
    (hx : ‖x‖ = 1) (hu : ‖u‖ = 1) (hr : 0 < r) (hs : 0 < s) :
    |((2 * (r : ℂ) * Complex.I * x * cis b) /
       (2 * (s : ℂ) * Complex.I * u * cis a)).arg| ≤
      |b - a| + |(x * conj u).arg| := by
  have he : (2 * (r : ℂ) * Complex.I * x * cis b) /
      (2 * (s : ℂ) * Complex.I * u * cis a) =
      ((r / s : ℝ) : ℂ) * cis (b - a + (x * conj u).arg) := by
    rw [cis_add, cis_arg (by rw [norm_mul, Complex.norm_conj, hx, hu, one_mul]),
      sub_eq_add_neg, cis_add, cis_neg, Complex.ofReal_div]
    have hn : u ≠ 0 := norm_ne_zero_iff.mp (by rw [hu]; exact one_ne_zero)
    have he : conj u = u⁻¹ := by
      apply mul_left_cancel₀ hn
      rw [Complex.mul_conj', hu, mul_inv_cancel₀ hn]
      simp
    rw [he]
    have h0 := cis_ne_zero a
    have h1 : (s : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hs.ne'
    have h2 := Complex.I_ne_zero
    field_simp
  rw [he, Complex.arg_real_mul _ (div_pos hr hs)]
  exact (abs_arg_cis _).trans (abs_add_le _ _)

end Erdos1045.Word
