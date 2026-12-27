module

public import Diameter.Defs
public import Diameter.FrozenTrig
public import Diameter.FrozenStep

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

def eps (n : ℕ) := 2 * sin (π / n) / n
def applied (n : ℕ) (ω : ℝ) := π / n + ω / n
def radial (n : ℕ) (ω : ℝ) := 2 * (1 - cos (applied n ω)) / eps n
def slack (n : ℕ) (b : ℝ) := 2 * (1 - cos b) / eps n

/-- The two scalar components of the chosen crossing in its midpoint frame. -/
structure Slot (n : ℕ) (σ q p ω h b : ℝ) : Prop where
  sign : |σ| = 1
  between : cos (applied n ω) ≤ cos b
  real : σ * eps n * (q * cos h + p * sin h) = 2 * (cos b - cos (applied n ω))
  imag : σ * eps n * (p * cos h - q * sin h) = 2 * sin b

variable {n : ℕ} {σ q p ω h b : ℝ} {r : Row}

theorem eps_bounds (hn : 128 ≤ n) : 6.28 ≤ (n : ℝ) ^ 2 * eps n ∧
    (n : ℝ) ^ 2 * eps n ≤ 6.284 := by
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : (0 : ℝ) < n := by linarith
  have he : (n : ℝ) ^ 2 * eps n = 2 * ((n : ℝ) * sin (π / n)) := by
    unfold eps
    field_simp
  obtain ⟨hl,hu⟩ := sin_scale hn'
  constructor <;> linarith only [he, hl, hu]

theorem eps_pos (hn : 128 ≤ n) : 0 < eps n := by
  have hh := (eps_bounds hn).1
  exact pos_of_mul_pos_right (by linarith only [hh] : 0 < (n : ℝ) ^ 2 * eps n) (sq_nonneg _)

theorem radial_error (hn : 128 ≤ n) (ω : ℝ) :
    |radial n ω - (Box.amplitude n + ω)| ≤ 0.16 * ω ^ 2 := by
  have he := eps_pos hn
  have hn₀ : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₁ := cos_tangent_abs (π / n) (applied n ω)
  rw [show applied n ω - π / n = ω / n by unfold applied; ring] at h₁
  have h₂ : (radial n ω - (Box.amplitude n + ω)) * eps n =
      -(2 * (cos (applied n ω) - cos (π / n) + sin (π / n) * (ω / n))) := by
    have ha : Box.amplitude n * eps n = 2 * (1 - cos (π / n)) := amplitude_identity hn
    rw [sub_mul, add_mul, ha, radial, div_mul_cancel₀ _ he.ne']
    unfold eps
    ring
  have h₃ : (ω / (n : ℝ)) ^ 2 ≤ 0.16 * ω ^ 2 * eps n := by
    rw [div_pow, div_le_iff₀ (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right (eps_bounds hn).1 (sq_nonneg ω), sq_nonneg ω]
  apply le_of_mul_le_mul_right _ he
  rw [← abs_of_pos he, ← abs_mul, abs_of_pos he, h₂, abs_neg, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  linarith only [h₁, h₃]

theorem Row.Valid.cos_lower (hr : r.Valid) (hh : |h| ≤ r.t) :
    1 - r.t ^ 2 / 2 ≤ cos h ∧ 0.996 ≤ 1 - r.t ^ 2 / 2 := by
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hh 2
  have h₂ := pow_le_pow_left₀ ((abs_nonneg _).trans hh) hr.t₁ 2
  rw [sq_abs] at h₁
  exact ⟨by linarith only [h₁, Real.one_sub_sq_div_two_le_cos (x := h)],
    by linarith only [h₂]⟩

theorem Row.Valid.sec_bound (hr : r.Valid) (hh : |h| ≤ r.t) :
    1 ≤ 1 / cos h ∧ 1 / cos h ≤ r.sec ∧ 1 / cos h - 1 ≤ 0.51 * h ^ 2 := by
  obtain ⟨hl, hp⟩ := hr.cos_lower hh
  have h₀ : 0 < cos h := by linarith
  refine ⟨(le_div_iff₀ h₀).mpr (by simpa using Real.cos_le_one h),
    one_div_le_one_div_of_le (by linarith) hl, ?_⟩
  rw [sub_le_iff_le_add, div_le_iff₀ h₀]
  linarith only [mul_le_mul_of_nonneg_right (hp.trans hl) (sq_nonneg h),
    Real.one_sub_sq_div_two_le_cos (x := h), sq_nonneg h]

theorem Slot.rewrite (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) :
    q * cos h + p * sin h = σ * (radial n ω - slack n b) := by
  have hsg : σ ^ 2 = 1 := by rw [← sq_abs, hs.sign]; norm_num
  apply mul_left_cancel₀ (eps_pos hn).ne'
  calc
    _ = σ * (σ * eps n * (q * cos h + p * sin h)) := by
      rw [← mul_assoc, ← mul_assoc, ← sq, hsg, one_mul]
    _ = _ := by
      rw [hs.real, radial, slack, ← sub_div, mul_left_comm (eps n),
        mul_div_cancel₀ _ (eps_pos hn).ne']
      ring

theorem Slot.radial_bounds (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) (_hr : r.Valid)
    (hω : |ω| ≤ 2 * r.box.s) :
    0 ≤ slack n b ∧ slack n b ≤ radial n ω ∧ radial n ω ≤ r.D := by
  have he := eps_pos hn
  have hc := hs.between
  refine ⟨div_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (cos_le_one b))) he.le,
    div_le_div_of_nonneg_right (by linarith) he.le, ?_⟩
  have h₁ := pow_le_pow_left₀ (abs_nonneg _) hω 2
  rw [sq_abs] at h₁
  unfold Row.D
  linarith only [le_of_abs_le (radial_error hn ω), (amplitude_bounds hn).2,
    le_of_abs_le hω, h₁]

end Erdos1045.Frozen
