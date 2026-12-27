module

public import Diameter.Defs
public import Diameter.FrozenSlot
public import Diameter.FrozenAngular

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

variable {n : ℕ} {σ q p ω h b : ℝ} {r : Row}

theorem Row.Valid.sec_pos (hr : r.Valid) : 0 < r.sec := by
  have ht := hr.nonneg_t
  have ht' := hr.t₁
  exact one_div_pos.mpr (by nlinarith)

theorem Slot.profile (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) (hr : r.Valid)
    (hω : |ω| ≤ 2 * r.box.s) (hh : |h| ≤ r.t) :
    |q| * (1 - r.t ^ 2 / 2) ≤ radial n ω + |h * p| := by
  obtain ⟨hl, hp⟩ := hr.cos_lower hh
  obtain ⟨h₀, h₁, _⟩ := hs.radial_bounds hn hr hω
  have hc : 0 < cos h := by linarith
  calc
    _ ≤ |q * cos h| := by
      rw [abs_mul, abs_of_pos hc]
      exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
    _ = |σ * (radial n ω - slack n b) - p * sin h| := by rw [← hs.rewrite hn, add_sub_cancel_right]
    _ ≤ _ := by
      apply (abs_sub _ _).trans
      rw [abs_mul, hs.sign, one_mul, abs_of_nonneg (sub_nonneg.mpr h₁), abs_mul, abs_mul, mul_comm |h|]
      exact add_le_add (sub_le_self _ h₀) (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg _))

def Row.slotError (r : Row) (ω h p : ℝ) :=
  0.16 * ω ^ 2 + 0.51 * r.D * h ^ 2 + r.sec * |h * p|

theorem Slot.center_error (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) (hr : r.Valid)
    (hω : |ω| ≤ 2 * r.box.s) (hh : |h| ≤ r.t) :
    |q - σ * (radial n ω - slack n b)| ≤ 0.51 * r.D * h ^ 2 + r.sec * |h * p| := by
  obtain ⟨hl, hp⟩ := hr.cos_lower hh
  obtain ⟨h₀, h₁, h₂⟩ := hs.radial_bounds hn hr hω
  obtain ⟨h₃, h₄, h₅⟩ := hr.sec_bound hh
  have hc : 0 < cos h := by linarith
  have hD := le_trans h₀ (h₁.trans h₂)
  have he : q - σ * (radial n ω - slack n b) =
      σ * (radial n ω - slack n b) * (1 / cos h - 1) - (1 / cos h) * (p * sin h) := by
    rw [← hs.rewrite hn]
    field_simp
    ring
  rw [he]
  apply (abs_sub _ _).trans
  rw [abs_mul, abs_mul, hs.sign, one_mul, abs_of_nonneg (sub_nonneg.mpr h₁),
    abs_of_nonneg (sub_nonneg.mpr h₃), abs_mul, abs_of_pos (one_div_pos.mpr hc),
    abs_mul, abs_mul, mul_comm |h|]
  exact add_le_add
    ((mul_le_mul ((sub_le_self _ h₀).trans h₂) h₅ (sub_nonneg.mpr h₃) hD).trans_eq (by ring))
    (mul_le_mul h₄ (mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (abs_nonneg p))
      (by positivity) hr.sec_pos.le)

theorem Slot.amplitude (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) (hr : r.Valid)
    (hω : |ω| ≤ 2 * r.box.s) (hh : |h| ≤ r.t) :
    |q| ≤ Box.amplitude n + ω + r.slotError ω h p := by
  have h := hs.center_error hn hr hω hh
  obtain ⟨h₀, h₁, _⟩ := hs.radial_bounds hn hr hω
  have hh' := abs_sub_abs_le_abs_sub q (σ * (radial n ω - slack n b))
  rw [abs_mul, hs.sign, one_mul, abs_of_nonneg (sub_nonneg.mpr h₁)] at hh'
  unfold Row.slotError
  linarith only [h, hh', h₀, le_of_abs_le (radial_error hn ω)]

theorem Slot.slack_bound (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) (hr : r.Valid)
    (hω : |ω| ≤ 2 * r.box.s) (hh : |h| ≤ r.t) :
    (n : ℝ) ^ 2 * slack n b ≤ 1.58 * (|p| + r.t * |q|) ^ 2 := by
  have he := eps_pos hn
  have ht := hr.t₁
  unfold Row.t at ht
  have hN : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hN₀ : 0 < (n : ℝ) := by linarith
  have hb : |applied n ω| ≤ 0.062 := by
    unfold applied
    rw [← add_div, abs_div, abs_of_pos hN₀, div_le_iff₀ hN₀]
    linarith only [pi_lt_d4, hN, abs_add_le π ω, abs_of_pos pi_pos, hω, ht]
  have hc : 0.998 ≤ cos b := by
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hb 2
    rw [sq_abs] at hsq
    linarith only [hsq, one_sub_sq_div_two_le_cos (x := applied n ω), hs.between]
  have h₀ : 0 ≤ slack n b := (hs.radial_bounds hn hr hω).1
  have h₁ : |p * cos h - q * sin h| ≤ |p| + r.t * |q| := by
    apply (abs_sub _ _).trans
    rw [abs_mul, abs_mul, mul_comm r.t]
    exact add_le_add (mul_le_of_le_one_right (abs_nonneg _) (abs_cos_le_one h))
      (mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs.trans hh) (abs_nonneg _))
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  rw [sq_abs] at h₂
  have h₃ : 2 * (1 + cos b) * slack n b = eps n * (p * cos h - q * sin h) ^ 2 := by
    have him := congrArg (fun y : ℝ => y ^ 2) hs.imag
    have hsg : σ ^ 2 = 1 := by rw [← sq_abs, hs.sign]; norm_num
    rw [mul_pow, mul_pow, hsg, one_mul] at him
    unfold slack
    field_simp
    linarith only [him, Real.sin_sq_add_cos_sq b]
  have h₄ := mul_le_mul_of_nonneg_left h₂ (show 0 ≤ (n : ℝ) ^ 2 * eps n by positivity)
  linarith only [h₄, mul_le_mul_of_nonneg_right (eps_bounds hn).2 (sq_nonneg (|p| + r.t * |q|)),
    congrArg (fun y : ℝ => (n : ℝ) ^ 2 * y) h₃,
    mul_le_mul_of_nonneg_right hc (show 0 ≤ (n : ℝ) ^ 2 * slack n b by positivity),
    sq_nonneg (|p| + r.t * |q|)]

theorem Slot.signed (hs : Slot n σ q p ω h b) (hn : 128 ≤ n) (hr : r.Valid)
    (hω : |ω| ≤ 2 * r.box.s) (hh : |h| ≤ r.t) :
    |q - σ * Box.amplitude n - σ * ω| ≤ r.slotError ω h p +
      1.58 / (n : ℝ) ^ 2 * (|p| + r.t * |q|) ^ 2 := by
  have h₀ := (hs.radial_bounds hn hr hω).1
  have hN : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hb : slack n b ≤ 1.58 / (n : ℝ) ^ 2 * (|p| + r.t * |q|) ^ 2 := by
    rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
    exact hs.slack_bound hn hr hω hh
  have hc := hs.center_error hn hr hω hh
  rw [show q - σ * Box.amplitude n - σ * ω = (q - σ * (radial n ω - slack n b)) +
      σ * ((radial n ω - (Box.amplitude n + ω)) - slack n b) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, hs.sign, one_mul]
  have hz := abs_sub (radial n ω - (Box.amplitude n + ω)) (slack n b)
  rw [abs_of_nonneg h₀] at hz
  unfold Row.slotError
  linarith only [hc, hb, hz, radial_error hn ω]

end Erdos1045.Frozen
