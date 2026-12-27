module

public import Diameter.Defs
public import Diameter.EvenGrid
public import Diameter.EvenTrialGeometry
public import Diameter.TailLog

/-!
# Product of the trial list

Summing over all ordered pairs is equivalent to summing over the initial
vertex and the offset. The half turn preserves the center difference and
negates the denominator, so the linear and cubic logarithm terms cancel.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Spectral

variable {n m : ℕ} [NeZero n] {C : ZMod n → ℂ}

theorem sites_factor (C : ZMod n → ℂ) (a i : ZMod n) :
    sites C (i + a) - sites C i =
      (1 + (shrink n : ℂ) * chord C a i) * (w (i + a) - w i) := by
  rw [sites_diff, add_mul, one_mul, mul_assoc, chord_mul]

omit [NeZero n] in
private theorem scaled_norm {z : ℂ} (hn : 128 ≤ n) :
    ‖(shrink n : ℂ) * z‖ ≤ ‖z‖ := by
  have ht := shrink_mem (show (128 : ℝ) ≤ n by exact_mod_cast hn)
  rw [norm_mul, Complex.norm_of_nonneg ht.1]
  exact mul_le_of_le_one_left (norm_nonneg _) ht.2

omit [NeZero n] in
private theorem scaled_small {z : ℂ} (hn : 128 ≤ n) (hz : ‖z‖ ≤ 1.8 / n) :
    ‖(shrink n : ℂ) * z‖ ≤ 0.018 := by
  refine ((scaled_norm hn).trans hz).trans ?_
  have hN : (128 : ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith)]
  linarith

omit [NeZero n] in
private theorem plus_ne_zero {z : ℂ} (hn : 128 ≤ n) (hz : ‖z‖ ≤ 1.8 / n) :
    1 + (shrink n : ℂ) * z ≠ 0 :=
  norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (Tail.one_add_lower (scaled_small hn hz)))

theorem EdgeBound.sites_injective (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) : Function.Injective (sites C) := by
  intro i j he
  by_contra hij
  have h := sites_factor C (i - j) j
  have hz := mul_ne_zero (plus_ne_zero hn (hb.chord_le hm hn hper (i - j) j))
    (w_diff_ne (sub_ne_zero.mpr hij) j)
  rw [← h, add_sub_cancel, he, sub_self] at hz
  exact hz rfl

theorem EdgeBound.trial_pos (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) : 0 < Δ (trial C) :=
  Δ_pos_iff.mpr ((hb.sites_injective hm hn hper).comp (ZMod.finEquiv n).injective)

theorem EdgeBound.log_ratio (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) :
    Real.log (Δ (trial C) / (n : ℝ) ^ n) =
      ∑ a, ∑ i, Real.log ‖1 + (shrink n : ℂ) * chord C a i‖ := by
  change Real.log (Δ (sites C ∘ ZMod.finEquiv n) / (n : ℝ) ^ n) = _
  rw [← log_chords (sites C) (hb.sites_injective hm hn hper)]
  refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · simp [ha]
  rw [chord, sites_factor, mul_div_cancel_right₀ _ (w_diff_ne ha i)]

theorem chord_shift (hm : n = 2 * m) (hper : ∀ i, C (i + (m : ZMod n)) = C i) (a i : ZMod n) :
    chord C a (i + (m : ZMod n)) = -chord C a i := by
  rw [chord, chord, add_right_comm i (m : ZMod n), hper, hper, w_opposite hm, w_opposite hm,
    show -w (i + a) - -w i = -(w (i + a) - w i) by ring, div_neg]

omit [NeZero n] in
private theorem paired_lower {z : ℂ} (hn : 128 ≤ n) (hz : ‖z‖ ≤ 1.8 / n) :
    shrink n ^ 2 * (z.im ^ 2 - z.re ^ 2) - 0.51 * (1.8 / n) ^ 2 * ‖z‖ ^ 2 ≤
      Real.log ‖1 + (shrink n : ℂ) * z‖ + Real.log ‖1 - (shrink n : ℂ) * z‖ := by
  let u : ℂ := (shrink n : ℂ) * z
  have hu : ‖u‖ ≤ 0.018 := scaled_small hn hz
  have hx : ‖(0 : ℂ)‖ ≤ 0 := by simp
  have h := Tail.prices_zero.paired hu hx
  have he := (abs_le.mp (Tail.prices_zero.pointwise hu hx)).1
  simp only [add_zero, norm_one, Real.log_one, mul_zero, zero_sub] at h
  simp only [norm_zero, mul_zero, zero_add] at he
  have hre : (u ^ 2).re = shrink n ^ 2 * (z.re ^ 2 - z.im ^ 2) := by
    simp only [u, pow_two, Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im]
    ring
  have hu' : ‖u‖ ≤ ‖z‖ := scaled_norm hn
  have he' : (‖u‖ ^ 2) ^ 2 ≤ (1.8 / n) ^ 2 * ‖z‖ ^ 2 := by
    rw [sq (‖u‖ ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hu'.trans hz) 2)
      (pow_le_pow_left₀ (norm_nonneg _) hu' 2) (by positivity) (by positivity)
  change _ ≤ Real.log ‖1 + u‖ + Real.log ‖1 - u‖
  rw [h, hre]
  linarith only [he, he']

private theorem sum_paired (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) (a : ZMod n) :
    shrink n ^ 2 * ((∑ i, (chord C a i).im ^ 2) - ∑ i, (chord C a i).re ^ 2) -
      0.51 * (1.8 / n) ^ 2 * (∑ i, ‖chord C a i‖ ^ 2) ≤
      2 * ∑ i, Real.log ‖1 + (shrink n : ℂ) * chord C a i‖ := by
  have h := sum_le_sum (s := univ) (fun i _ => paired_lower hn (hb.chord_le hm hn hper a i))
  have he : (∑ i, Real.log ‖1 - (shrink n : ℂ) * chord C a i‖) =
      ∑ i, Real.log ‖1 + (shrink n : ℂ) * chord C a i‖ := by
    refine Fintype.sum_equiv (Equiv.addRight (m : ZMod n)) _ _ fun i => ?_
    change _ = Real.log ‖1 + (shrink n : ℂ) * chord C a (i + (m : ZMod n))‖
    rw [chord_shift hm hper, mul_neg, sub_eq_add_neg]
  rw [sum_add_distrib, he, ← two_mul, sum_sub_distrib, ← mul_sum, ← mul_sum,
    sum_sub_distrib] at h
  exact h

theorem EdgeBound.log_lower (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) :
    shrink n ^ 2 * (imagEnergy C - realEnergy C) -
      0.51 * (1.8 / n) ^ 2 * energy C ≤ Real.log (Δ (trial C) / (n : ℝ) ^ n) := by
  have h := sum_le_sum (s := univ) (fun a _ => sum_paired hb hm hn hper a)
  rw [sum_sub_distrib, ← mul_sum, ← mul_sum, ← mul_sum, sum_sub_distrib] at h
  rw [hb.log_ratio hm hn hper, imagEnergy, realEnergy, energy]
  linarith only [h]

/-- Price of the trial in terms of the signed chord energy. -/
theorem EdgeBound.trial_lower (hb : EdgeBound C) (hm : n = 2 * m) (hn : 128 ≤ n)
    (hper : ∀ i, C (i + (m : ZMod n)) = C i) (hE : energy C ≤ 0.52) :
    imagEnergy C - realEnergy C - 0.9 / (n : ℝ) ^ 2 ≤ Real.log (Δ (trial C) / (n : ℝ) ^ n) := by
  apply trial_price (by exact_mod_cast hn) _ hE (hb.log_lower hm hn hper)
  have h : 0 ≤ realEnergy C := by unfold realEnergy; positivity
  linarith only [hE, h, real_add_imag_energy C]

end Erdos1045.EvenTrial
