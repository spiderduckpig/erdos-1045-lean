module

public import Diameter.EvenContactDefs
public import Diameter.BoxChartRange
public import Diameter.FrozenActual
import Diameter.BuildAfterWordBranch

@[expose] public section

noncomputable section

namespace Erdos1045.EvenContact

open Real
open Frozen (eps cis_re cis_im)
open Box.Chart (Domain E F G)

variable {n : ℕ} [NeZero n]

/-- Difference of the two points of a chosen crossing, in the midpoint frame. -/
def seam (s : Fin n → Bool) (θ : Fin n → ℝ) (v : ZMod n → ℂ) (q : Fin n → ℝ)
    (i : Fin n) : ℂ :=
  (D θ i : ℂ) * Word.cis (h θ i) +
    (σ s i : ℂ) * (eps n : ℂ) * ((q i : ℂ) + (p v q i : ℂ) * Complex.I)

variable {s : Fin n → Bool} {θ q : Fin n → ℝ} {v : ZMod n → ℂ} {i : Fin n}

theorem seam_re (s : Fin n → Bool) (θ : Fin n → ℝ) (v : ZMod n → ℂ) (q : Fin n → ℝ)
    (i : Fin n) :
    (seam s θ v q i).re = D θ i * cos (h θ i) + σ s i * eps n * q i := by
  simp only [seam, Complex.add_re, Complex.mul_re, Complex.mul_im, Complex.ofReal_im,
    Complex.ofReal_re, cis_re, Complex.I_re, Complex.I_im]
  ring

theorem seam_im (s : Fin n → Bool) (θ : Fin n → ℝ) (v : ZMod n → ℂ) (q : Fin n → ℝ)
    (i : Fin n) :
    (seam s θ v q i).im = E (D θ i) (h θ i) (r s v q i) := by
  simp only [seam, Complex.add_im, Complex.mul_im, Complex.mul_re, Complex.ofReal_im,
    Complex.ofReal_re, cis_im, Complex.I_re, Complex.I_im, E, r]
  ring

private theorem norm_re_im (z : ℂ) : ‖z‖^2 = z.re^2 + z.im^2 := by
  rw [Complex.sq_norm, Complex.normSq_apply]
  ring

omit [NeZero n] in
private theorem sign_square (s : Fin n → Bool) (i : Fin n) : σ s i ^ 2 = 1 := by
  rw [← sq_abs, abs_σ, one_pow]

/-- The prescribed diagonal uses the positive square-root branch. -/
theorem seam_pos (hn : 128 ≤ n) (hd : Domain n (D θ i) (h θ i) (r s v q i))
    (hq : |q i| ≤ 1.8) : 0 < (seam s θ v q i).re := by
  have hn' : (128 : ℝ) ≤ n := hd.hn
  have hn₂ : (16384 : ℝ) ≤ (n : ℝ)^2 := by nlinarith only [hn']
  have hx : 11/(n : ℝ)^2 ≤ 0.001 :=
    (div_le_iff₀ (by positivity)).mpr (by linarith only [hn₂])
  have hD : 1.99 ≤ D θ i := by linarith only [hd.lower,hx]
  have ht : |h θ i| ≤ 0.003 := by
    linarith only [hd.h_small, Box.Chart.small_bound hn']
  have ht₂ : h θ i ^ 2 ≤ 0.003 ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) ht 2
  have hc : 0.99 ≤ cos (h θ i) := by linarith only [ht₂,hd.cos_error.2]
  have he := Frozen.eps_pos hn
  have he' : eps n ≤ 0.001 := by
    linarith only [(Frozen.eps_bounds hn).2, mul_le_mul_of_nonneg_right hn₂ he.le]
  have hr : |σ s i * eps n * q i| ≤ 0.001*1.8 := by
    rw [abs_mul, abs_mul, abs_σ, one_mul, abs_of_pos he]
    exact mul_le_mul he' hq (abs_nonneg _) (by norm_num)
  rw [seam_re]
  linarith only [(abs_le.mp hr).1, mul_le_mul hD hc (by norm_num) hd.D_nonneg]

theorem fixed_of_seam (hn : 128 ≤ n) (hd : Domain n (D θ i) (h θ i) (r s v q i))
    (hq : |q i| ≤ 1.8) (hc : ‖seam s θ v q i‖ = 2) :
    q i = rhs s θ v q i := by
  have hsq := norm_re_im (seam s θ v q i)
  rw [hc, seam_im] at hsq
  have hF : F (E (D θ i) (h θ i) (r s v q i)) = (seam s θ v q i).re := by
    rw [F, show 4 - E (D θ i) (h θ i) (r s v q i)^2 = (seam s θ v q i).re ^ 2
      by linarith only [hsq], sqrt_sq (seam_pos hn hd hq).le]
  rw [rhs, G, hF, seam_re, eq_div_iff (Frozen.eps_pos hn).ne']
  linarith only [congrArg (fun t : ℝ => t * eps n * q i) (sign_square s i)]

omit [NeZero n] in
private theorem eps_ne (hn : 3 ≤ n) : eps n ≠ 0 := by
  have hn' : (1 : ℝ) < n := by exact_mod_cast (by omega : 1 < n)
  have hs := sin_pos_of_pos_of_lt_pi (show 0 < π / n by positivity)
    (div_lt_self pi_pos hn')
  exact ne_of_gt (by unfold eps; positivity)

theorem seam_of_fixed (hn : 3 ≤ n) (he : q i = rhs s θ v q i)
    (hE : |E (D θ i) (h θ i) (r s v q i)| ≤ 2) :
    ‖seam s θ v q i‖ = 2 := by
  rw [rhs, eq_div_iff (eps_ne hn)] at he
  have hr : (seam s θ v q i).re = F (E (D θ i) (h θ i) (r s v q i)) := by
    rw [seam_re, show σ s i * eps n * q i = σ s i * (q i * eps n) by ring,
      he, ← mul_assoc, ← pow_two, sign_square, one_mul, G]
    ring
  have hsq := pow_le_pow_left₀ (abs_nonneg _) hE 2
  rw [sq_abs] at hsq
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_two).mp
  rw [norm_re_im, hr, seam_im, F, sq_sqrt (by linarith only [hsq])]
  ring

end Erdos1045.EvenContact

