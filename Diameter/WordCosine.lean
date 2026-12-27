module

public import Diameter.WordSine
public import Diameter.TailKernel

/-!
# Off-diagonal signs for the sampled sine weight
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Word.Sine

open Finset Spectral Real
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- Angular multiplier with the zero mode set to zero. -/
def weight (k : ZMod n) : ℝ :=
  sine n k.val ^ 2 / ((k.val : ℝ) * (n - (k.val : ℝ)))

def leftPart (k : ZMod n) : ℝ := sine n k.val ^ 2 / (k.val : ℝ)

def kernel (j : ZMod n) : ℝ := ∑ k : ZMod n, weight k * (w (j * k)).re

@[simp] theorem weight_zero (n : ℕ) [NeZero n] : weight (0 : ZMod n) = 0 := by
  simp [weight]

theorem weight_nonneg (k : ZMod n) : 0 ≤ weight k :=
  div_nonneg (sq_nonneg _) (mul_nonneg (by positivity) (sub_nonneg.mpr
    (by exact_mod_cast k.val_lt.le)))

theorem split_weight (k : ZMod n) :
    weight k = (n : ℝ)⁻¹ * (leftPart k + leftPart (-k)) := by
  by_cases hk : k = 0
  · simp [hk, leftPart]
  let : NeZero k := ⟨hk⟩
  have hp : 0 < (k.val : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (fun h => hk (by rw [← ZMod.natCast_zmod_val k, h, Nat.cast_zero]))
  have hu : (k.val : ℝ) < n := by exact_mod_cast k.val_lt
  have hn : 0 < (n : ℝ) := hp.trans hu
  have he := sub_pos.mpr hu
  rw [weight, leftPart, leftPart, ZMod.val_neg_of_ne_zero k, sine_reflect k.val_lt.le,
    Nat.cast_sub k.val_lt.le]
  field_simp
  ring

theorem kernel_split (j : ZMod n) :
    kernel j = (n : ℝ)⁻¹ * (2 * ∑ k : ZMod n, leftPart k * (w (j * k)).re) := by
  have he : (∑ k : ZMod n, leftPart (-k) * (w (j * k)).re) =
      ∑ k : ZMod n, leftPart k * (w (j * k)).re := by
    refine Fintype.sum_equiv (Equiv.neg _) _ _ fun k => ?_
    change _ = leftPart (-k) * (w (j * -k)).re
    rw [mul_neg, ← conj_w, Complex.conj_re]
  simp_rw [kernel, split_weight, mul_assoc (n : ℝ)⁻¹, add_mul]
  rw [← mul_sum, sum_add_distrib, he, two_mul]

theorem kernel_nonpos (hn : 2 ≤ n) {j : ZMod n} (hj : j ≠ 0) : kernel j ≤ 0 := by
  rw [kernel_split]
  apply mul_nonpos_of_nonneg_of_nonpos (by positivity)
  apply mul_nonpos_of_nonneg_of_nonpos (by norm_num)
  have hp : 0 < j.val := Nat.pos_of_ne_zero (fun h => hj (by rw [← ZMod.natCast_zmod_val j, h, Nat.cast_zero]))
  have ht := transform_nonpos hn hp j.val_lt
  rw [← Fin.sum_univ_eq_sum_range] at ht
  refine le_trans (le_of_eq ?_) ht
  refine Fintype.sum_equiv (ZMod.finEquiv n).symm.toEquiv _ _ fun k => ?_
  have hv : ((ZMod.finEquiv n).symm k).val = k.val := by
    rw [← Tail.finEquiv_val, RingEquiv.apply_symm_apply]
  have hw := Tail.wave_exp (j.val : ℤ) k
  rw [Int.cast_natCast, ZMod.natCast_zmod_val] at hw
  change _ = sin (((ZMod.finEquiv n).symm k).val * (π / n)) ^ 2 *
    cos (2 * ((ZMod.finEquiv n).symm k).val * (j.val * (π / n))) / ((ZMod.finEquiv n).symm k).val
  rw [hv, leftPart, hw, Complex.exp_ofReal_mul_I_re, sine, Box.wave, Box.angle,
    Int.cast_natCast, show π * k.val / n = k.val * (π / n) by ring,
    show 2 * (k.val * π / n) * j.val = 2 * k.val * (j.val * (π / n)) by ring]
  ring

end Erdos1045.Word.Sine
