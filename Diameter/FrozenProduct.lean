module

public import Diameter.Defs
public import Diameter.FrozenRadial

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

theorem product_square {x y c d s : ℝ} (h₁ : x ^ 2 + c ^ 2 = 1)
    (h₂ : y ^ 2 + d ^ 2 = 1) (hs : s ^ 2 = 1) :
    ((x + s * y) ^ 2 + (s * (d - c)) ^ 2) * ((x - s * y) ^ 2 + (s * (d - c)) ^ 2) =
      4 * (s * (d - c)) ^ 2 := by
  have hh : (s * y) ^ 2 + (s * (d - c)) ^ 2 = 1 - 2 * d * c + c ^ 2 := by
    rw [mul_pow, mul_pow, hs]
    linarith only [h₂]
  calc
    _ = (x ^ 2 + ((s * y) ^ 2 + (s * (d - c)) ^ 2)) ^ 2 - 4 * x ^ 2 * (s * y) ^ 2 := by ring
    _ = _ := by
      rw [hh, show x ^ 2 = 1 - c ^ 2 by linarith only [h₁], mul_pow, mul_pow, hs,
        show y ^ 2 = 1 - d ^ 2 by linarith only [h₂]]
      ring

theorem turn_square (R : ℂ) (h L A B : ℝ) (hr : L * (R.re * cos h + R.im * sin h) = B)
    (hi : L * (R.re * sin h - R.im * cos h) = A) :
    (L * ‖R‖) ^ 2 = B ^ 2 + A ^ 2 := by
  rw [← hr, ← hi, mul_pow, sq_norm]
  have hh := Real.sin_sq_add_cos_sq h
  linarith only [congrArg (fun x => L ^ 2 * (R.re ^ 2 + R.im ^ 2) * x) hh]

variable {n : ℕ} {σ q p ω h b : ℝ} {D C : ℂ}

/-- The angular part of a single edge in the radial and transverse frame. -/
structure Direction (n : ℕ) (h ω : ℝ) (D : ℂ) : Prop where
  real : sin (π / n) * D.re = sin (applied n ω) * cos h
  imag : sin (π / n) * D.im = sin (applied n ω) * sin h

theorem Slot.product (hs : Slot n σ q p ω h b) (hn : 128 ≤ n)
    (hd : Direction n h ω D) (hp : p = (n : ℝ) * C.re) (hq : q = -(n : ℝ) * C.im) :
    |q * cos h + p * sin h| = (n : ℝ) * sin (π / n) / 2 * (‖D + C‖ * ‖D - C‖) := by
  have hnn : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith only [hnn]
  let L := sin (π / n)
  let t := applied n ω
  have hL : 0 < L := pos_of_mul_pos_right
    (by linarith only [(sin_scale hnn).1] : 0 < (n : ℝ) * L) hn₀.le
  have hw : σ ^ 2 = 1 := by rw [← sq_abs, hs.sign]; norm_num
  have h₁ : L * (C.re * sin h - C.im * cos h) = σ * (cos b - cos t) := by
    have h₀ := hs.real
    rw [eps, hp, hq] at h₀
    field_simp at h₀
    unfold L t
    apply mul_left_cancel₀ (show σ ≠ 0 from abs_ne_zero.mp (by rw [hs.sign]; norm_num))
    rw [← mul_assoc σ σ, ← sq, hw, one_mul]
    linarith only [h₀]
  have h₂ : L * (C.re * cos h + C.im * sin h) = σ * sin b := by
    have h₀ := hs.imag
    rw [eps, hp, hq] at h₀
    field_simp at h₀
    unfold L
    apply mul_left_cancel₀ (show σ ≠ 0 from abs_ne_zero.mp (by rw [hs.sign]; norm_num))
    rw [← mul_assoc σ σ, ← sq, hw, one_mul]
    linarith only [h₀]
  have hd₁ : L * (D.re * cos h + D.im * sin h) = sin t := by
    rw [mul_add, ← mul_assoc, ← mul_assoc L, show L * D.re = sin t * cos h from hd.real,
      show L * D.im = sin t * sin h from hd.imag]
    linarith only [congrArg (fun x => sin t * x) (sin_sq_add_cos_sq h)]
  have hd₂ : L * (D.re * sin h - D.im * cos h) = 0 := by
    rw [mul_sub, ← mul_assoc, ← mul_assoc L, show L * D.re = sin t * cos h from hd.real,
      show L * D.im = sin t * sin h from hd.imag]
    ring
  have hu := turn_square (D + C) h L (σ * (cos b - cos t)) (sin t + σ * sin b)
    (by rw [Complex.add_re, Complex.add_im]; linarith only [hd₁, h₂])
    (by rw [Complex.add_re, Complex.add_im]; linarith only [hd₂, h₁])
  have hv := turn_square (D - C) h L (-(σ * (cos b - cos t))) (sin t - σ * sin b)
    (by rw [Complex.sub_re, Complex.sub_im]; linarith only [hd₁, h₂])
    (by rw [Complex.sub_re, Complex.sub_im]; linarith only [hd₂, h₁])
  rw [neg_sq] at hv
  have he := congrArg₂ (· * ·) hu hv
  rw [product_square (sin_sq_add_cos_sq t) (sin_sq_add_cos_sq b) hw, ← h₁] at he
  change _ = (n : ℝ) * L / 2 * _
  apply (sq_eq_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, hp, hq]
  apply mul_left_cancel₀ (pow_ne_zero 2 hL.ne')
  linarith only [congrArg (fun x => (n : ℝ) ^ 2 * x) he]

end Erdos1045.Frozen
