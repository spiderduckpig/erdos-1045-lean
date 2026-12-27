module

public import Diameter.GraphMultiplier
public import Mathlib.Analysis.Real.Sqrt

/-!
# Bounds for the linear force in the two component energies
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral Real

variable {n : ℕ} [NeZero n]

def tangential (z : ZMod n → ℂ) (l : ZMod n) : ℝ :=
  (n : ℝ) ^ 2 * ‖imHat (chord z 1) l‖ ^ 2

theorem tangential_nonneg (z : ZMod n → ℂ) (l : ZMod n) : 0 ≤ tangential z l := by
  unfold tangential
  positivity

theorem sum_tangential (z : ZMod n → ℂ) :
    ∑ l, tangential z l = (n : ℝ) * ∑ i, (chord z 1 i).im ^ 2 := by
  have he := parseval (fun i => ((chord z 1 i).im : ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs] at he
  rw [he]
  unfold tangential imHat
  rw [← mul_sum,sq,mul_assoc]

theorem real_projection (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hln : l.val+2 ≤ n) :
    (n : ℝ)^2 / 2 * g n l.val * ‖reHat (chord z 1) l‖ ^ 2 ≤ modeX z l := by
  have h0 : l ≠ 0 := fun h => by rw [h,ZMod.val_zero] at hl; omega
  linarith only [(mode_pair_bounds z hl hln).1,modeI_sub_modeX z h0]

theorem real_cost (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hln : l.val+2 ≤ n) :
    ‖((n * g n l.val * shift n l.val : ℝ) : ℂ) * reHat (chord z 1) l‖ ≤
      √(2 * g n l.val) * √(modeX z l) := by
  have hg := g_nonneg n l.val
  have hx := modeX_nonneg z l
  have hs : |shift n l.val| ≤ 1 := by
    rw [shift_eq hl hln,abs_neg]
    exact abs_cos_le_one _
  rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_mul,abs_of_nonneg (by positivity :
    0 ≤ (n : ℝ) * g n l.val)]
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_of_le_one_right (by positivity) hs) (norm_nonneg _)) ?_
  rw [← sqrt_mul (by positivity)]
  apply le_sqrt_of_sq_le
  linarith only [mul_le_mul_of_nonneg_left (real_projection z hl hln) hg]

theorem imag_cost (z : ZMod n → ℂ) (l : ZMod n) :
    ‖((n * scale n l.val : ℝ) : ℂ) * (imHat (chord z 1) l * Complex.I)‖ ≤
      √(scale n l.val ^ 2) * √(tangential z l) := by
  rw [norm_mul,norm_mul,Complex.norm_I,mul_one,Complex.norm_real,Real.norm_eq_abs,abs_mul,
    Nat.abs_cast,sqrt_sq_eq_abs,tangential,Real.sqrt_mul (by positivity),
    Real.sqrt_sq (by positivity : 0 ≤ (n : ℝ)),Real.sqrt_sq (norm_nonneg _)]
  exact le_of_eq (by ring)

theorem field_cost (z : ZMod n → ℂ) (hn : 2 < n) (l : ZMod n) :
    ‖reHat (field z) l‖ ≤
      (if l = 0 then ‖reHat (field z) 0‖ else 0) +
      √(2 * g n l.val) * √(modeX z l) +
      √(scale n l.val ^ 2) * √(tangential z l) := by
  by_cases h0 : l = 0
  · rw [h0,ite_eq_left rfl]
    exact (le_add_of_nonneg_right (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  rw [ite_eq_right h0,zero_add]
  by_cases h : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · rw [← mul_one ‖_‖, ← norm_phase n l.val, ← norm_mul, reHat_field_interior z h.1 h.2]
    exact (norm_add_le _ _).trans (add_le_add (real_cost z h.1 h.2) (imag_cost z l))
  have he : reHat (field z) l = 0 := by
    rcases eq_one_or_neg_one h0 h with rfl | rfl
    · exact reHat_field_first z hn
    · rw [reHat_neg,reHat_field_first z hn,map_zero]
  rw [he,norm_zero]
  positivity

def amp (η : ZMod n → ℝ) (l : ZMod n) : ℝ := ‖hat (fun i => (η i : ℂ)) l‖

def power (η : ZMod n → ℝ) (l : ZMod n) : ℝ := amp η l ^ 2

theorem power_nonneg (η : ZMod n → ℝ) (l : ZMod n) : 0 ≤ power η l := sq_nonneg _

theorem power_neg (η : ZMod n → ℝ) (l : ZMod n) : power η (-l) = power η l := by
  rw [power,power,amp,amp,hat_real_neg,RCLike.norm_conj]

def price (η : ZMod n → ℝ) (c : ℕ → ℝ) : ℝ := ∑ l, power η l * c l.val

def Lx (η : ZMod n → ℝ) : ℝ := price η (fun j => 2 * g n j)

def Ly (η : ZMod n → ℝ) : ℝ := price η (fun j => scale n j ^ 2)

theorem price_nonneg (η : ZMod n → ℝ) {c : ℕ → ℝ} (hc : ∀ j, 0 ≤ c j) :
    0 ≤ price η c := sum_nonneg (fun l _ => mul_nonneg (power_nonneg η l) (hc _))

theorem weighted (η : ZMod n → ℝ) {c : ℕ → ℝ} {e : ZMod n → ℝ}
    (hc : ∀ j, 0 ≤ c j) (he : ∀ l, 0 ≤ e l) :
    ∑ l, amp η l * (√(c l.val) * √(e l)) ≤ √(price η c * ∑ l, e l) := by
  have hf (l : ZMod n) : 0 ≤ power η l * c l.val :=
    mul_nonneg (power_nonneg _ _) (hc _)
  rw [Real.sqrt_mul (price_nonneg η hc)]
  refine le_trans (le_of_eq ?_) (Real.sum_sqrt_mul_sqrt_le univ hf he)
  refine sum_congr rfl fun l _ => ?_
  rw [Real.sqrt_mul (power_nonneg _ _),power,Real.sqrt_sq (show 0 ≤ amp η l from norm_nonneg _),
    mul_assoc]

theorem amp_zero_le {η : ZMod n → ℝ} (hη : ∀ i, |η i| = 1) : amp η 0 ≤ 1 := by
  rw [amp,hat_zero,norm_mul,norm_inv,Complex.norm_natCast,inv_mul_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) :
    (0 : ℝ) < n),mul_one]
  refine le_trans (norm_sum_le _ _) ?_
  simp only [Complex.norm_real,Real.norm_eq_abs,hη,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one]
  exact le_rfl

theorem sum_power {η : ZMod n → ℝ} (hη : ∀ i, |η i| = 1) : ∑ l, power η l = 1 := by
  apply mul_left_cancel₀ (NeZero.ne (n : ℝ))
  rw [mul_one]
  have h := parseval (fun i => (η i : ℂ))
  simp only [Complex.norm_real,Real.norm_eq_abs,hη,one_pow,sum_const,card_univ,ZMod.card,
    nsmul_eq_mul,mul_one] at h
  exact h.symm

theorem average_le (z : ZMod n → ℂ) (η : ZMod n → ℝ) :
    |∑ i, η i * (field z i).re| / (n : ℝ) ≤ ∑ l, amp η l * ‖reHat (field z) l‖ := by
  rw [div_le_iff₀ (Nat.cast_pos.mpr (NeZero.pos n) : (0 : ℝ) < n),mul_comm,← Real.norm_eq_abs,
    ← Complex.norm_real,Complex.ofReal_sum]
  simp only [Complex.ofReal_mul]
  rw [sum_mul_eq_sum_hat,norm_mul,Complex.norm_natCast]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine (norm_sum_le _ _).trans (sum_le_sum fun l _ => ?_)
  change _ ≤ amp η l * ‖reHat (field z) l‖
  rw [norm_mul,hat_real_neg (fun i => (field z i).re),RCLike.norm_conj]
  exact le_rfl

theorem linear_price (z : ZMod n → ℂ) (hn : 2 < n) {η : ZMod n → ℝ}
    (hη : ∀ i, |η i| = 1) :
    |∑ i, η i * (field z i).re| / (n : ℝ) ≤ ‖reHat (field z) 0‖ +
      √(Lx η * realEnergy z) + √(Ly η * ((n : ℝ) * ∑ i, (chord z 1 i).im ^ 2)) := by
  refine (average_le z η).trans ?_
  have hs := sum_le_sum (s := univ) (fun l _ => mul_le_mul_of_nonneg_left
    (field_cost z hn l) (show 0 ≤ amp η l from norm_nonneg _))
  simp only [mul_add,sum_add_distrib,mul_ite,mul_zero,sum_ite_eq',mem_univ,ite_true] at hs
  rw [← sum_modeX,← sum_tangential]
  refine hs.trans (add_le_add (add_le_add
    (mul_le_of_le_one_left (norm_nonneg _) (amp_zero_le hη)) ?_) ?_)
  · exact weighted η (c := fun j => 2 * g n j)
      (fun _ => mul_nonneg (by norm_num) (g_nonneg _ _)) (modeX_nonneg z)
  · exact weighted η (c := fun j => scale n j ^ 2)
      (fun _ => sq_nonneg _) (tangential_nonneg z)

end Erdos1045.Radial
