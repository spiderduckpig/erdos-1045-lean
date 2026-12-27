module

public import Diameter.FrozenFrame
public import Diameter.SecantCaps
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildAfterEvenPairs

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Frozen Finset

/-- A uniform family of secants for references within distance x of 1. -/
structure DiskPrice (b R x d h L K c l k : ℝ) : Prop where
  small : x < 1
  positive : 0 ≤ x
  cosine : 0 ≤ d
  unit : d^2 + x^2 ≤ 1
  sector : b ≤ 1
  angle : 1 - (1-b^2/2)*d + b*x ≤ h
  lower : 0 ≤ L
  upper : L < 1
  radius : L * (1-x+2*R) ≤ 3*(1-x)
  high : 0 < K
  disc : h*(1+L)^2 ≤ (1-L)*((K+L)*(2-h)-2*(1+L))
  pen : K < c
  real : (l*(1-x^2)^2 + c*x^2)*(c+L) ≤ L*c
  imag : K*c ≤ (k*(1-x^2)^2 - c*x^2)*(c-K)

namespace DiskPrice

variable {b R x d h L K c l k : ℝ} {X Y a : ℂ} (p : DiskPrice b R x d h L K c l k)

include p

theorem projection (hx : ‖X‖ ≤ x) :
    d * ‖1 + X‖ ≤ (1 + X).re ∧ |(1 + X).im| ≤ x * ‖1 + X‖ := by
  have he : ‖X‖^2 = ‖1+X‖^2 - 2*(1+X).re + 1 := by
    rw [sq_norm, sq_norm]
    simp only [Complex.add_re, Complex.add_im, Complex.one_re, Complex.one_im]
    ring
  have hu := pow_le_pow_left₀ (norm_nonneg _) hx 2
  have hx₀ := p.positive
  refine ⟨by linarith only [he, hu, p.unit, sq_nonneg (‖1+X‖-d)], ?_⟩
  apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
  rw [sq_abs, mul_pow]
  have hs := sq_norm (1+X)
  rw [he] at hu
  linarith only [hs, mul_le_mul_of_nonneg_right hu (sq_nonneg ‖1+X‖),
    sq_nonneg (‖1+X‖^2-(1+X).re)]

theorem relative (hx : ‖X‖ ≤ x) (ha : |a.arg| ≤ b) :
    (1-h) * ‖a / (1+X)‖ ≤ (a / (1+X)).re := by
  have hn := norm_pos_iff.mpr (one_add_ne_zero (hx.trans_lt p.small))
  have hb := (abs_nonneg _).trans ha
  have he := p.sector
  have hd := p.cosine
  obtain ⟨hr, hi⟩ := p.projection hx
  have hc := (mul_nonneg hd hn.le).trans hr
  refine le_trans ?_ (Secant.relative_cosine (by linarith only [he, Real.pi_gt_three]) ha hc)
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply sub_le_sub_left
  rw [Secant.height, sub_le_comm, le_div_iff₀ hn]
  have hc' : 0 ≤ 1-b^2/2 := by nlinarith
  linarith only [mul_le_mul (one_sub_sq_div_two_le_cos (x := b)) hr (by positivity)
      (hc'.trans one_sub_sq_div_two_le_cos),
    mul_le_mul (sin_le hb) hi (abs_nonneg _) hb,
    mul_le_mul_of_nonneg_right p.angle hn.le]

theorem log_ratio (hx : ‖X‖ ≤ x) (hn : 1 + X + Y ≠ 0)
    (hw : ‖1 + X + Y‖ ≤ R) (ha : |(1 + X + Y).arg| ≤ b) :
    2 * log ‖1 + Y / (1+X)‖ ≤ 2 * (Y / (1+X)).re -
      L * (Y / (1+X)).re^2 + K * (Y / (1+X)).im^2 := by
  have hf := hx.trans_lt p.small
  have hq : Secant.Sector (1 + Y / (1+X)) h L K := by
    rw [quotient_eq hf]
    refine ⟨p.relative hx ha, p.lower, p.upper, ?_, add_nonneg p.high.le p.lower, p.disc⟩
    rw [norm_div]
    have hr := div_le_div₀ ((norm_nonneg _).trans hw) hw (sub_pos.mpr p.small)
      ((sub_le_sub_left hx 1).trans (norm_add_one_lower X))
    have hR : L * (1 + 2 * (R/(1-x))) ≤ 3 := by
      have hx' := sub_pos.mpr p.small
      field_simp
      linarith only [p.radius]
    linarith only [hR, mul_le_mul_of_nonneg_left hr p.lower]
  exact Secant.log_secant hq (by rw [quotient_eq hf]; exact div_ne_zero hn (one_add_ne_zero hf))

theorem penalty (hx : ‖X‖ ≤ x) (Y : ℂ) :
    -L * (Y / (1+X)).re^2 + K * (Y / (1+X)).im^2 ≤ -l * Y.re^2 + k * Y.im^2 := by
  let e := Complex.ofReal (1 - x^2) * (Y / (1+X)) - Y
  have hh : ‖e‖^2 ≤ x^2 * ‖Y‖^2 := inversion_error hx p.small Y
  rw [sq_norm, sq_norm] at hh
  have hc := p.high.trans p.pen
  have hp := add_pos_of_pos_of_nonneg hc p.lower
  have h₁ := complete_real hp Y.re e.re
  have h₂ := complete_imag (sub_pos.mpr p.pen) Y.im e.im
  have hre : Y.re + e.re = (1-x^2) * (Y / (1+X)).re := by
    simp only [e, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have him : Y.im + e.im = (1-x^2) * (Y / (1+X)).im := by
    simp only [e, Complex.sub_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  rw [hre] at h₁
  rw [him] at h₂
  have hu : 0 < 1-x^2 := by nlinarith only [p.positive, p.small]
  apply le_of_mul_le_mul_left _ (pow_pos hu 2)
  linarith only [h₁, h₂, mul_le_mul_of_nonneg_left hh hc.le,
    mul_le_mul_of_nonneg_right ((le_div_iff₀ hp).mpr p.real) (sq_nonneg Y.re),
    mul_le_mul_of_nonneg_right ((div_le_iff₀ (sub_pos.mpr p.pen)).mpr p.imag) (sq_nonneg Y.im)]

theorem chord (hx : ‖X‖ ≤ x) (hn : 1 + X + Y ≠ 0)
    (hw : ‖1 + X + Y‖ ≤ R) (ha : |(1 + X + Y).arg| ≤ b) :
    2 * log ‖1 + X + Y‖ ≤ 2 * log ‖1+X‖ + 2 * (Y/(1+X)).re -
      l*Y.re^2 + k*Y.im^2 := by
  have he := p.log_ratio hx hn hw ha
  have hf := hx.trans_lt p.small
  rw [quotient_eq hf, norm_div, Real.log_div (norm_ne_zero_iff.mpr hn)
    (norm_ne_zero_iff.mpr (one_add_ne_zero hf))] at he
  linarith only [he, p.penalty hx Y]

end DiskPrice

def Fits {ι : Type*} (f : Frame ι) (b R x : ℝ) : Prop :=
  ∀ i, ‖f.X i‖ ≤ x ∧ 1 + f.X i + (f.Z i + f.U i) ≠ 0 ∧
    ‖1 + f.X i + (f.Z i + f.U i)‖ ≤ R ∧ |(1 + f.X i + (f.Z i + f.U i)).arg| ≤ b

def pairUpper (x l k : ℝ) (X Z V : ℂ) : ℝ :=
  -(X^2).re + ‖X‖^4/2 + 2*Z.re - 2*(X*V).re +
    2/(1-x^2) * (‖X‖^2 * ‖Z‖ + x * (‖X‖^2 * ‖V‖)) -
    l*(Z.re^2+V.re^2) + k*(Z.im^2+V.im^2)

variable {ι : Type*} [Fintype ι] {b R x d h L K c l k : ℝ} {f : Frame ι}

theorem disk_bound (p : DiskPrice b R x d h L K c l k) (hf : Fits f b R x) :
    f.objective ≤ f.model + fourth f.X / 2 + f.linear - 2*f.cross +
      2/(1-x^2) * (mixed f.X f.Z + x * mixed f.X f.U) -
      l*(realSq f.Z + realSq f.U) + k*(imagSq f.Z + imagSq f.U) := by
  have hp (i : ι) : f.logTerm i + f.logTerm (f.flip i) ≤
      2 * pairUpper x l k (f.X i) (f.Z i) (f.U i) := by
    obtain ⟨hx,hn,hw,ha⟩ := hf i
    have h₁ := p.chord hx hn hw ha
    have h₂ := hf (f.flip i)
    rw [f.forced, f.angle, f.free, ← sub_eq_add_neg] at h₂
    have h₃ := p.chord h₂.1 h₂.2.1 h₂.2.2.1 h₂.2.2.2
    rw [← sub_eq_add_neg, ← sub_eq_add_neg] at h₃
    unfold Frame.logTerm pairUpper
    rw [f.forced, f.angle, f.free, ← sub_eq_add_neg, ← sub_eq_add_neg]
    simp only [Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im] at h₁ h₃
    linarith only [h₁, h₃, paired_log (hx.trans_lt p.small), paired_linear hx p.small (f.Z i) (f.U i)]
  have he := sum_le_sum (s := univ) fun i _ => hp i
  rw [sum_add_distrib, Equiv.sum_comp f.flip f.logTerm, ← mul_sum, ← two_mul] at he
  refine (le_of_mul_le_mul_left he (by norm_num)).trans_eq ?_
  simp only [pairUpper, Frame.model, fourth, Frame.linear, Frame.cross, mixed, realSq, imagSq,
    sum_add_distrib, sum_sub_distrib, div_eq_mul_inv, ← sum_mul, ← mul_sum]

end Erdos1045.Filters
