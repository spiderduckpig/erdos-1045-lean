module

public import Diameter.Defs
public import Diameter.Secant
public import Diameter.SecantAngles
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Diameter.BuildAfterMatrixParameters

/-!
# From regular-chord bounds to the relative secant

The angle cap of the actual chord is measured against the regular polygon.
The positive real part and the absolute imaginary part of the reference
chord give a bound on the relative cosine, without choosing a branch of a
difference of arguments.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real

variable {a c : ℂ} {b R L K h : ℝ}

def height (c : ℂ) (b : ℝ) : ℝ :=
  1 - (cos b * c.re - sin b * |c.im|) / ‖c‖

theorem angle_parts (hb : b < π / 2) (ha : |a.arg| ≤ b) :
    ‖a‖ * cos b ≤ a.re ∧ |a.im| ≤ ‖a‖ * sin b := by
  have hx := abs_le.mp ha
  have hs : |sin a.arg| ≤ sin b := by
    refine abs_le.mpr ⟨?_, sin_le_sin_of_le_of_le_pi_div_two
      (by linarith only [hb, hx.1]) hb.le hx.2⟩
    rw [← sin_neg]
    exact sin_le_sin_of_le_of_le_pi_div_two (neg_le_neg hb.le) (hx.2.trans hb.le) hx.1
  constructor
  · exact (mul_le_mul_of_nonneg_left (cos_lower hb ha) (norm_nonneg _)).trans_eq
      (Complex.norm_mul_cos_arg _)
  · rw [← Complex.norm_mul_sin_arg a, abs_mul, abs_of_nonneg (norm_nonneg a)]
    exact mul_le_mul_of_nonneg_left hs (norm_nonneg _)

/-- The worst sign of the relative rotation is opposite to that of the
imaginary part of the reference. -/
theorem relative_cosine (hb : b < π / 2) (ha : |a.arg| ≤ b) (hc : 0 ≤ c.re) :
    (1 - height c b) * ‖a / c‖ ≤ (a / c).re := by
  have ⟨hr, hi⟩ := angle_parts hb ha
  have hneg := neg_abs_le (a.im * c.im)
  rw [abs_mul] at hneg
  have hdot : ‖a‖ * (cos b * c.re - sin b * |c.im|) ≤ a.re * c.re + a.im * c.im := by
    linarith only [mul_le_mul_of_nonneg_right hr hc,
      mul_le_mul_of_nonneg_right hi (abs_nonneg c.im), hneg]
  rw [height, sub_sub_cancel, norm_div, Complex.div_re, ← add_div,
    Complex.normSq_eq_norm_sq, div_mul_div_comm, ← sq, mul_comm _ ‖a‖]
  exact div_le_div_of_nonneg_right hdot (sq_nonneg _)

/-- Only the reference and the scalar caps enter this test. -/
structure PairTest (c : ℂ) (b R L K : ℝ) : Prop where
  angle : b < π / 2
  re : 0 ≤ c.re
  lower : 0 ≤ L
  upper : L < 1
  radius : L * (1 + 2 * (R / ‖c‖)) ≤ 3
  coeff : 0 ≤ K + L
  disc : height c b * (1 + L) ^ 2 ≤
    (1 - L) * ((K + L) * (2 - height c b) - 2 * (1 + L))

/-- One way to check a pair uses just the explicit lower bound for `K`. -/
theorem PairTest.of_formula (hb : b < π / 2) (hc : 0 ≤ c.re)
    (hh : 0 ≤ height c b) (hh' : height c b < 2)
    (hl : 0 ≤ L) (hu : L < 1) (hr : L * (1 + 2 * (R / ‖c‖)) ≤ 3)
    (hk : 1 + 2 * height c b * (1 + L) / ((2 - height c b) * (1 - L)) ≤ K) :
    PairTest c b R L K := by
  have hp := mul_pos (sub_pos.mpr hh') (sub_pos.mpr hu)
  have h1 := (div_le_iff₀ hp).mp (le_sub_iff_add_le'.mpr hk)
  have h2 : 0 ≤ 2 * height c b * (1 + L) / ((2 - height c b) * (1 - L)) :=
    div_nonneg (by positivity) hp.le
  exact ⟨hb, hc, hl, hu, hr, by linarith only [h2, hk, hl], by linarith only [h1]⟩

/-- Another way is the strict discriminant test with the factor of four. -/
theorem PairTest.of_discriminant (hb : b < π / 2) (hc : 0 ≤ c.re)
    (hl : 0 < L) (hu : L < 1) (hr : L * (1 + 2 * (R / ‖c‖)) < 3) (hk : 0 ≤ K)
    (hd : 4 * height c b * (1 + L) ^ 2 <
      4 * (1 - L) * ((K + L) * (2 - height c b) - 2 * (1 + L))) :
    PairTest c b R L K :=
  ⟨hb, hc, hl.le, hu, hr.le, add_nonneg hk hl.le, by linarith only [hd]⟩

theorem PairTest.sector (H : PairTest c b R L K) (hr : ‖a‖ ≤ R) (ha : |a.arg| ≤ b) :
    Sector (a / c) (height c b) L K := by
  refine ⟨relative_cosine H.angle ha H.re, H.lower, H.upper, ?_, H.coeff, H.disc⟩
  rw [norm_div]
  have h := div_le_div_of_nonneg_right hr (norm_nonneg c)
  linarith only [H.radius, mul_le_mul_of_nonneg_left h H.lower]

variable {n : ℕ} {w z₀ z : Fin n → ℂ} {B U l k : Fin n → Fin n → ℝ}

/-- Magnitude and angle localization in the regular frame. -/
def ChordCaps (w z : Fin n → ℂ) (B U : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, j < i → ‖(z i - z j) / (w i - w j)‖ ≤ U i j ∧
    |((z i - z j) / (w i - w j)).arg| ≤ B i j

/-- A finite family of scalar tests at the reference coordinates. -/
def PairTests (w z₀ : Fin n → ℂ) (B U l k : Fin n → Fin n → ℝ) : Prop :=
  ∀ i j, j < i → PairTest ((z₀ i - z₀ j) / (w i - w j)) (B i j) (U i j) (l i j) (k i j)

theorem PairTests.bounds (tests : PairTests w z₀ B U l k) (hw : Function.Injective w)
    (caps : ChordCaps w z B U) : Bounds z₀ z l k := by
  intro i j hij
  have h := (tests i j hij).sector (caps i j hij).1 (caps i j hij).2
  rw [div_div_div_cancel_right₀ (sub_ne_zero.mpr (hw.ne hij.ne'))] at h
  exact ⟨_, h⟩

end Erdos1045.Secant
