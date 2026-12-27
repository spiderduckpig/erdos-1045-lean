module

public import Diameter.Defs
public import Diameter.TailVariance
public import Diameter.FourierEdge
import Diameter.BuildGroup0100

/-!
# The angular pairing on the cyclic grid

The Fourier estimate works without deleting the zero frequency if the
absolute potential is centered before applying Parseval.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Spectral
open scoped Real ComplexConjugate

variable {n : ℕ} [NeZero n]

def forward (f : ZMod n → ℝ) (i : ZMod n) : ℝ := f (i + 1) - f i

def fluctuation (g : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  |g i| - (n : ℝ)⁻¹ * ∑ j, |g j|

def realList (f : ZMod n → ℝ) (i : ZMod n) : ℂ := f i

theorem sum_forward (f : ZMod n → ℝ) : (∑ i, forward f i) = 0 := by
  unfold forward
  rw [sum_sub_distrib]
  exact sub_eq_zero.mpr (Equiv.sum_comp (Equiv.addRight 1) f)

theorem norm_hat_forward (f : ZMod n → ℝ) (k : ZMod n) :
    ‖hat (realList (forward f)) k‖ = 2 * sine n k.val * ‖hat (realList f) k‖ := by
  have he : realList (forward f) = fun i => realList f (i + 1) - realList f i := by
    funext i
    simp [realList, forward]
  have hz : 0 ≤ sine n k.val := by
    by_cases hk : k.val = 0
    · simp [sine, hk]
    · exact (sine_pos (Nat.pos_of_ne_zero hk) k.val_lt).le
  have hw := w_natCast_sub_one n k.val
  rw [ZMod.natCast_zmod_val] at hw
  rw [he, hat_sub, hat_translate, one_mul, ← sub_one_mul, hw]
  simp only [norm_mul, Complex.norm_two, Complex.norm_of_nonneg hz, Complex.norm_I,
    Spectral.norm_phase, mul_one]

theorem real_parseval (f : ZMod n → ℝ) :
    ∑ k, ‖hat (realList f) k‖ ^ 2 = (n : ℝ)⁻¹ * ∑ i, f i ^ 2 := by
  have h := parseval (realList f)
  simp only [realList, Complex.norm_real, Real.norm_eq_abs, sq_abs] at h
  rw [h, inv_mul_cancel_left₀ (NeZero.ne (n : ℝ))]

theorem difference_energy (f : ZMod n → ℝ) :
    4 * (∑ k : ZMod n, (sine n k.val * ‖hat (realList f) k‖) ^ 2) =
      (n : ℝ)⁻¹ * ∑ i, forward f i ^ 2 := by
  rw [← real_parseval, mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [norm_hat_forward]
  ring

theorem sine_weight (k : ZMod n) :
    sine n k.val ≤ 4 * ((n : ℝ)⁻¹) ^ 2 * ((k.val : ℝ) * (n - (k.val : ℝ))) := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hk : (k.val : ℝ) ≤ n := by exact_mod_cast k.val_lt.le
  have hs := sine_parabola (x := (k.val : ℝ) / n) (by positivity) ((div_le_one hn).mpr hk)
  rw [← mul_div_assoc] at hs
  refine hs.trans_eq ?_
  field_simp

theorem centered_variation (g : ZMod n → ℝ)
    (hd : (n : ℝ)⁻¹ * ∑ i, forward g i ^ 2 ≤ (12.568 * (n : ℝ)⁻¹) ^ 2) :
    (∑ k : ZMod n, (sine n k.val * ‖hat (realList (fluctuation g)) k‖) ^ 2) ≤
      (6.284 * (n : ℝ)⁻¹) ^ 2 := by
  have he : (∑ i, forward (fluctuation g) i ^ 2) ≤ ∑ i, forward g i ^ 2 := by
    refine sum_le_sum fun i _ => ?_
    simp only [forward, fluctuation, sub_sub_sub_cancel_right]
    exact abs_difference _ _
  have hm := (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (n : ℝ)⁻¹)).trans hd
  rw [← difference_energy] at hm
  linarith only [hm]

theorem spectral_pairing (θ g : ZMod n → ℝ) :
    |∑ i, |g i| * forward θ i| ≤ (n : ℝ) *
      (2 * ∑ k : ZMod n, sine n k.val * ‖hat (realList θ) k‖ *
        ‖hat (realList (fluctuation g)) k‖) := by
  have hcenter : (∑ i, |g i| * forward θ i) = ∑ i, forward θ i * fluctuation g i := by
    simp only [fluctuation, mul_sub, sum_sub_distrib, ← sum_mul, sum_forward, zero_mul,
      sub_zero]
    exact sum_congr rfl fun i _ => mul_comm _ _
  have he : (↑(∑ i, forward θ i * fluctuation g i) : ℂ) =
      ∑ i, realList (forward θ) i * realList (fluctuation g) i := by
    simp only [Complex.ofReal_sum, Complex.ofReal_mul, realList]
  rw [hcenter, ← Real.norm_eq_abs, ← Complex.norm_real, he, sum_mul_eq_sum_hat,
    norm_mul, Complex.norm_natCast]
  refine mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans ?_) (Nat.cast_nonneg _)
  rw [mul_sum]
  refine le_of_eq (sum_congr rfl fun i _ => ?_)
  have hc : hat (realList (fluctuation g)) (-i) =
      conj (hat (realList (fluctuation g)) i) := hat_real_neg _ _
  rw [norm_mul, norm_hat_forward, hc, RCLike.norm_conj]
  ring

/-- Sharp angular estimate for a real potential with the spectral and first-difference
bounds of the sign model. -/
theorem angular_bound (f g θ : ZMod n → ℝ) {S : ℝ} (hs : 0 ≤ S)
    (hθ : energy (realList θ) ≤ S ^ 2) (hf : ∀ i, |f i| ≤ 1.571)
    (hspec : (∑ i, g i ^ 2) ≤ 0.251 * ∑ i, f i * g i)
    (hd : (n : ℝ)⁻¹ * ∑ i, forward g i ^ 2 ≤ (12.568 * (n : ℝ)⁻¹) ^ 2) :
    |∑ i, |g i| * forward θ i| / 2 ≤ 3.16 * S * (n : ℝ)⁻¹ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hc : (n : ℝ)⁻¹ * (Fintype.card (ZMod n) : ℝ) = 1 := by
    rw [ZMod.card, inv_mul_cancel₀ hn.ne']
  have hv := absolute_variance f g (by positivity : 0 ≤ (n : ℝ)⁻¹) hc hf hspec
  have hv' : (∑ k, ‖hat (realList (fluctuation g)) k‖ ^ 2) ≤ 0.198 ^ 2 := by
    rw [real_parseval]
    exact hv
  have hen : (∑ k : ZMod n, (k.val : ℝ) * (n - (k.val : ℝ)) *
      ‖hat (realList θ) k‖ ^ 2) ≤ 2 * (n : ℝ)⁻¹ * S ^ 2 := by
    rw [energy_eq_sum] at hθ
    have ht := mul_le_mul_of_nonneg_left hθ (by positivity : 0 ≤ 2 * (n : ℝ)⁻¹)
    rw [← mul_assoc, show 2 * (n : ℝ)⁻¹ * (n / 2) = 1 by field_simp, one_mul] at ht
    exact ht
  have hk (k : ZMod n) (_ : k ∈ univ) :
      0 ≤ (k.val : ℝ) * (n - (k.val : ℝ)) :=
    mul_nonneg (by positivity) (sub_nonneg.mpr (by exact_mod_cast k.val_lt.le))
  have hz (k : ZMod n) (_ : k ∈ univ) : 0 ≤ sine n k.val := by
    by_cases h : k.val = 0
    · simp [sine, h]
    exact (sine_pos (Nat.pos_of_ne_zero h) k.val_lt).le
  have hb := angular_spectral univ _ _ _ _ (by positivity : 0 ≤ (n : ℝ)⁻¹) hs hk hz
    (fun i _ => sine_weight i) hen hv' (centered_variation g hd)
  have ht := (spectral_pairing θ g).trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hb (by norm_num : (0 : ℝ) ≤ 2)) hn.le)
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  refine ht.trans_eq ?_
  field_simp

end Erdos1045.Tail
