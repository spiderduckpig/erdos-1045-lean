module

public import Diameter.ProjectionMatching
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterBoxResponseMoment

/-!
# Radial forces at a contact equilibrium

All sums here are directed. Ratios on the diagonal are one, so their
contributions to the linear and quadratic remainders vanish.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset

variable {n : ℕ} {z w : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

def ratio (z w : Fin n → ℂ) (i j : Fin n) : ℂ :=
  if i = j then 1 else (z i - z j) / (w i - w j)

def factor (w : Fin n → ℂ) (i j : Fin n) : ℂ := 2 * w i / (w i - w j)

def cot (w : Fin n → ℂ) (i j : Fin n) : ℝ := (factor w i j).im

def linear (z w : Fin n → ℂ) (i : Fin n) : ℝ :=
  -∑ j, (factor w i j * (ratio z w i j - 1)).re

def residual (c : ℂ) : ℂ := (c - 1)^2 / c

def error (z w : Fin n → ℂ) (i j : Fin n) : ℂ := residual (ratio z w i j)

def quadratic (z w : Fin n → ℂ) (i : Fin n) : ℝ :=
  ∑ j, ((error z w i j).re - cot w i j * (error z w i j).im)

def defect (z w : Fin n → ℂ) (μ : Fin n → Fin n → ℝ) (i : Fin n) : ℝ :=
  (∑ j, μ i j) - ((n : ℝ) - 1) - linear z w i - quadratic z w i

@[simp] theorem ratio_diag (z w : Fin n → ℂ) (i : Fin n) : ratio z w i i = 1 := by
  simp [ratio]

theorem ratio_symm (z w : Fin n → ℂ) (i j : Fin n) : ratio z w i j = ratio z w j i := by
  by_cases h : i = j
  · rw [h]
  simp only [ratio, ite_eq_right h, ite_eq_right (Ne.symm h)]
  rw [← neg_sub (z i) (z j), ← neg_sub (w i) (w j), neg_div_neg_eq]

theorem ratio_ne_zero (hz : Function.Injective z) (hw : Function.Injective w) (i j : Fin n) :
    ratio z w i j ≠ 0 := by
  unfold ratio
  split
  · exact one_ne_zero
  · rename_i h
    exact div_ne_zero (sub_ne_zero.mpr (hz.ne h)) (sub_ne_zero.mpr (hw.ne h))

theorem factor_re (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1)
    {i j : Fin n} (hij : i ≠ j) : (factor w i j).re = 1 := by
  have h₀ : Complex.normSq (w i - w j) ≠ 0 :=
    mt Complex.normSq_eq_zero.mp (sub_ne_zero.mpr (hw.ne hij))
  have h₁ : Complex.normSq (w i) = Complex.normSq (w j) := by
    rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq, hu, hu]
  rw [factor, Complex.div_re, ← add_div, div_eq_iff h₀]
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re,
    Complex.mul_im, Complex.re_ofNat, Complex.im_ofNat] at *
  linarith only [h₁]

theorem cot_antisymm (w : Fin n → ℂ) (i j : Fin n) : cot w i j = -cot w j i := by
  have h : (factor w i j + factor w j i).im = 0 := by
    unfold factor
    rw [← neg_sub (w i) (w j), div_neg, ← sub_eq_add_neg, ← sub_div, ← mul_sub]
    by_cases he : w i - w j = 0
    · simp [he]
    · rw [mul_div_cancel_right₀ _ he]
      simp
  rw [Complex.add_im] at h
  exact eq_neg_of_add_eq_zero_left h

theorem residual_eq {c : ℂ} (hc : c ≠ 0) : residual c = c + c⁻¹ - 2 := by
  unfold residual
  field_simp
  ring

theorem residual_norm (c : ℂ) : ‖residual c‖ = ‖c-1‖^2 / ‖c‖ := by
  rw [residual, norm_div, norm_pow]

theorem residual_im_sq {c : ℂ} (hc : c ≠ 0) :
    (residual c).im^2 =
      ((‖c‖ - 1)^2 / ‖c‖) * (‖c‖ + 1/‖c‖ + 2) * (c.im / ‖c‖)^2 := by
  have hn := norm_ne_zero_iff.mpr hc
  rw [residual_eq hc, Complex.sub_im, Complex.add_im, Complex.inv_im,
    Complex.normSq_eq_norm_sq, Complex.im_ofNat]
  field_simp
  ring

theorem force_le (h : Equilibrium z μ) (hu : ∀ i, ‖w i‖ = 1) (i : Fin n) :
    ∑ j, (2 * w i / (z i - z j)).re ≤ ∑ j, μ i j := by
  have h₀ := congrArg (fun c : ℂ => (2 * w i * c).re) (h.balance i)
  have h₁ (j : Fin n) :
      (2 * w i * (((1 - μ i j : ℝ) : ℂ) / (z i - z j))).re =
        (2 * w i / (z i - z j)).re - μ i j * (2 * w i / (z i - z j)).re := by
    rw [show 2 * w i * (((1 - μ i j : ℝ) : ℂ) / (z i - z j)) =
      ((1 - μ i j : ℝ) : ℂ) * (2 * w i / (z i - z j)) by ring]
    simp [sub_mul]
  simp only [mul_sum, Complex.re_sum, h₁, sum_sub_distrib, mul_zero, Complex.zero_re] at h₀
  rw [sub_eq_zero.mp h₀]
  refine sum_le_sum fun j _ => ?_
  by_cases he : ‖z i - z j‖ = 2
  · have he' := Complex.re_le_norm (2 * w i / (z i - z j))
    rw [norm_div, norm_mul, hu, he] at he'
    exact mul_le_of_le_one_right (h.nonneg i j) (by simpa using he')
  · simp [h.support i j he]

theorem force_expansion (hz : Function.Injective z) (hw : Function.Injective w)
    (hu : ∀ i, ‖w i‖ = 1) (i j : Fin n) :
    (2 * w i / (z i - z j)).re = (if i = j then 0 else 1) -
      (factor w i j * (ratio z w i j - 1)).re +
      ((error z w i j).re - cot w i j * (error z w i j).im) := by
  by_cases h : i = j
  · subst j; simp [error, residual]
  have hq := factor_re hw hu h
  have hr := ratio_ne_zero hz hw i j
  have he : factor w i j / ratio z w i j = 2 * w i / (z i - z j) := by
    rw [factor, ratio, ite_eq_right h, div_div_div_cancel_right₀ (sub_ne_zero.mpr (hw.ne h))]
  have hc : 2 * w i / (z i - z j) =
      factor w i j - factor w i j * (ratio z w i j - 1) + factor w i j * error z w i j := by
    rw [← he, error, residual_eq hr, div_eq_mul_inv]
    ring
  rw [hc, Complex.add_re, Complex.sub_re, hq, ite_eq_right h,
    Complex.mul_re (factor w i j) (error z w i j), hq, one_mul]
  rfl

theorem defect_nonneg (h : Equilibrium z μ) (hz : Function.Injective z)
    (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1) (i : Fin n) :
    0 ≤ defect z w μ i := by
  have h₀ := force_le h hu i
  simp_rw [force_expansion hz hw hu, sum_add_distrib, sum_sub_distrib] at h₀
  have hs : ∑ j : Fin n, (if i = j then (0:ℝ) else 1) = (n : ℝ) - 1 := by
    have he (j : Fin n) : (if i = j then (0:ℝ) else 1) =
        1 - (if i = j then 1 else 0) := by split <;> norm_num
    simp_rw [he, sum_sub_distrib]
    simp
  rw [hs] at h₀
  unfold defect linear quadratic
  rw [sum_sub_distrib]
  linarith only [h₀]


private theorem sum_antisymm {F : Fin n → Fin n → ℝ}
    (h : ∀ i j, F i j = - F j i) : ∑ i, ∑ j, F i j = 0 := by
  have hs : ∑ i, ∑ j, F i j = -(∑ i, ∑ j, F i j) := by
    conv_rhs => rw [sum_comm]
    simp only [← sum_neg_distrib]
    exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => h i j
  linarith

theorem sum_quadratic (z w : Fin n → ℂ) :
    ∑ i, quadratic z w i = ∑ i, ∑ j, (error z w i j).re := by
  simp only [quadratic, sum_sub_distrib]
  rw [sum_antisymm (F := fun i j => cot w i j * (error z w i j).im), sub_zero]
  intro i j
  unfold error
  rw [cot_antisymm w i j, ratio_symm z w i j, neg_mul]

theorem sum_linear (z w : Fin n → ℂ) (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1) :
    ∑ i, linear z w i = ∑ i, ∑ j, (1 - (ratio z w i j).re) := by
  have he (i j : Fin n) :
      (factor w i j * (ratio z w i j - 1)).re =
        -(1 - (ratio z w i j).re) - cot w i j * (ratio z w i j).im := by
    by_cases hij : i = j
    · subst j; simp
    rw [Complex.mul_re, factor_re hw hu hij, Complex.sub_re, Complex.sub_im]
    simp [cot]
  unfold linear
  simp only [he, sum_sub_distrib, sum_neg_distrib]
  rw [sum_antisymm (F := fun i j => cot w i j * (ratio z w i j).im)]
  · ring
  · intro i j
    rw [cot_antisymm w i j, ratio_symm z w i j, neg_mul]

theorem total_defect [NeZero n] (h : Equilibrium z μ) (hz : Function.Injective z) (w : Fin n → ℂ) :
    ∑ i, defect z w μ i = -(∑ i, linear z w i) - ∑ i, ∑ j, (error z w i j).re := by
  have hn : 1 ≤ n := Nat.one_le_iff_ne_zero.mpr
    (NeZero.ne n)
  simp only [defect, sum_sub_distrib, h.total hz, sum_quadratic, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_sub hn, Nat.cast_one]
  ring

theorem sum_defect_le [NeZero n] (h : Equilibrium z μ) (hz : Function.Injective z)
    (hl : 0 ≤ ∑ i, linear z w i) :
    ∑ i, defect z w μ i ≤ ∑ i, ∑ j, ‖error z w i j‖ := by
  rw [total_defect h hz]
  have he : -(∑ i, ∑ j, (error z w i j).re) ≤ ∑ i, ∑ j, ‖error z w i j‖ := by
    simp only [← sum_neg_distrib]
    exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
      (neg_le_abs _).trans (Complex.abs_re_le_norm _)
  linarith only [hl, he]

def crossError (z w : Fin n → ℂ) (η : Fin n → ℝ) : ℝ :=
  ∑ i, ∑ j, if η i = η j then 0 else |cot w i j| * |(error z w i j).im|

theorem signed_quadratic_le (z w : Fin n → ℂ) (η : Fin n → ℝ) (hη : ∀ i, |η i| = 1) :
    |∑ i, η i * quadratic z w i| ≤ (∑ i, ∑ j, ‖error z w i j‖) + crossError z w η := by
  let F (i j : Fin n) := η i * (cot w i j * (error z w i j).im)
  let C (i j : Fin n) := if η i = η j then F i j else 0
  have hc : ∑ i, ∑ j, C i j = 0 := by
    apply sum_antisymm
    intro i j
    unfold C F error
    by_cases he : η i = η j
    · rw [he, cot_antisymm w i j, ratio_symm z w i j]
      simp
    · simp [he, Ne.symm he]
  have hf : |∑ i, ∑ j, F i j| ≤ crossError z w η := by
    have h₁ : ∑ i, ∑ j, F i j = ∑ i, ∑ j, (F i j - C i j) := by
      simp only [sum_sub_distrib, hc, sub_zero]
    rw [h₁]
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    unfold C
    by_cases he : η i = η j
    · simp [he]
    · simp [he, F, abs_mul, hη]
  have hg : |∑ i, ∑ j, η i * (error z w i j).re| ≤ ∑ i, ∑ j, ‖error z w i j‖ := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ =>
      (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun j _ => ?_))
    rw [abs_mul, hη, one_mul]
    exact Complex.abs_re_le_norm _
  simp only [quadratic, mul_sum, mul_sub, sum_sub_distrib]
  exact (abs_sub _ _).trans (add_le_add hg hf)

theorem signed_force_bound [NeZero n] (h : Equilibrium z μ) (hz : Function.Injective z)
    (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1) (hl : 0 ≤ ∑ i, linear z w i)
    (η : Fin n → ℝ) (hη : ∀ i, |η i| = 1) :
    |∑ i, η i * ((∑ j, μ i j) - ((n:ℝ) - 1))| ≤
      |∑ i, η i * linear z w i| + 2 * (∑ i, ∑ j, ‖error z w i j‖) + crossError z w η := by
  have hd : |∑ i, η i * defect z w μ i| ≤ ∑ i, ∑ j, ‖error z w i j‖ := by
    refine (abs_sum_le_sum_abs _ _).trans (le_trans (sum_le_sum ?_) (sum_defect_le h hz hl))
    intro i _
    rw [abs_mul, hη, one_mul, abs_of_nonneg (defect_nonneg h hz hw hu i)]
  have he : ∑ i, η i * ((∑ j, μ i j) - ((n:ℝ) - 1)) =
      (∑ i, η i * linear z w i) + (∑ i, η i * quadratic z w i) + ∑ i, η i * defect z w μ i := by
    rw [← sum_add_distrib, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by unfold defect; ring
  rw [he]
  refine (abs_add_le _ _).trans ((add_le_add (abs_add_le _ _) hd).trans ?_)
  linarith only [signed_quadratic_le z w η hη]

theorem cut_force_bound [NeZero n] (h : Equilibrium z μ) (hz : Function.Injective z)
    (hw : Function.Injective w) (hu : ∀ i, ‖w i‖ = 1) (hl : 0 ≤ ∑ i, linear z w i)
    (a b : Fin n) :
    |cutSum μ a b| ≤ |∑ i, cutSign a b i * linear z w i| +
      2 * (∑ i, ∑ j, ‖error z w i j‖) + crossError z w (cutSign a b) :=
  signed_force_bound h hz hw hu hl (cutSign a b) (fun i => by unfold cutSign; split <;> simp)

end Erdos1045.Projection
