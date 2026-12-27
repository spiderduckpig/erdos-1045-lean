module

public import Diameter.Defs
public import Diameter.BoxQuarter
import Diameter.BuildAfterFrozenAccelRMS

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green

open Real Finset

variable {m : ℕ}

theorem total_cos {n l : ℕ} (hl : 0 < l) (hn : l < n) :
    (∑ j : Fin n, cos (wave n l j.val)) = 0 := by
  let _ : NeZero n := ⟨by omega⟩
  have h := Spectral.sum_w_mul (l : ZMod n)
  rw [ite_eq_right (show (l : ZMod n) ≠ 0 from fun h =>
      (Nat.not_dvd_of_pos_of_lt hl hn) ((ZMod.natCast_eq_zero_iff l n).mp h)),
    ← Equiv.sum_comp (ZMod.finEquiv n).toEquiv] at h
  have he := congrArg Complex.re h
  simpa only [Complex.re_sum, Complex.zero_re, RingEquiv.toEquiv_eq_coe, RingEquiv.coe_toEquiv,
    wave_exp, Complex.exp_ofReal_mul_I_re] using he

theorem total_cos_mul {l : ℕ} (hl : 2 ≤ l) (hn : l + 1 < 2 * m) :
    (∑ j : Fin (2 * m), cos (wave (2 * m) l j.val) * cos (b m * j.val)) = 0 := by
  have h : ∀ j : ℕ, cos (wave (2 * m) l j) * cos (b m * j) =
      (cos (wave (2 * m) (l + 1) j) + cos (wave (2 * m) (l - 1) j)) / 2 := by
    intro j
    rw [wave_eq, wave_eq, wave_eq, Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega),
      Nat.cast_one, add_mul, sub_mul, one_mul, cos_add, cos_sub]
    ring
  simp only [h, ← sum_div, sum_add_distrib]
  rw [total_cos (by omega) hn, total_cos (by omega) (by omega)]
  norm_num

theorem total_kernel_mul (m : ℕ) :
    (∑ j : Fin (2 * m), kernel (2 * m) j.val * cos (b m * j.val)) = 0 := by
  simp only [kernel, sum_mul]
  rw [sum_comm]
  refine sum_eq_zero fun l _ => ?_
  by_cases hl : active (2 * m) l.val
  · have h₁ := hl.2.1
    have h₂ := hl.2.2
    simp only [mul_assoc, ← mul_sum, total_cos_mul (show 2 ≤ l.val by omega)
      (show l.val + 1 < 2 * m by omega), mul_zero]
  · simp [gamma, hl]

theorem total_cos_sq (hm : 2 ≤ m) :
    (∑ j : Fin (2 * m), cos (b m * j.val) ^ 2) = (m : ℝ) := by
  have he : ∀ j : ℕ, cos (b m * j) ^ 2 = (cos (wave (2 * m) 2 j) + 1) / 2 := by
    intro j
    rw [wave_eq, Nat.cast_ofNat, cos_two_mul]
    ring
  simp only [he, ← sum_div, sum_add_distrib, total_cos (show 0 < 2 by decide)
    (show 2 < 2 * m by omega), sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  push_cast
  ring

theorem quarter_kernel_mul (hm : 0 < m) :
    kernel (2 * m) 0 / 2 +
      (∑ j ∈ Icc 1 (h m), kernel (2 * m) j * cos (b m * j)) = 0 := by
  have he := sum_quarter hm (fun j => kernel (2 * m) j * cos (b m * j))
    (by
      intro j
      rw [Nat.cast_add, Nat.cast_add, mul_add, b_mul_m hm, add_comm π, cos_add_pi,
        add_comm (m : ℤ), kernel_antiperiodic hm, neg_mul_neg])
    (by
      intro j hj
      rw [reflect_kernel hm hj, reflect_cos hm hj, neg_mul_neg])
    (by
      intro hp
      rw [quarter_cos hm hp, mul_zero])
  rw [total_kernel_mul] at he
  simp only [Nat.cast_zero, mul_zero, cos_zero, mul_one] at he
  linarith

theorem quarter_cos_sq (hm : 2 ≤ m) :
    1 / 2 + (∑ j ∈ Icc 1 (h m), cos (b m * j) ^ 2) = (m : ℝ) / 4 := by
  have hm' : 0 < m := by omega
  have he := sum_quarter hm' (fun j => cos (b m * j) ^ 2)
    (by
      intro j
      rw [Nat.cast_add, mul_add, b_mul_m hm', add_comm π, cos_add_pi, neg_sq])
    (by
      intro j hj
      rw [reflect_cos hm' hj, neg_sq])
    (by
      intro hp
      rw [quarter_cos hm' hp]
      norm_num)
  rw [total_cos_sq hm] at he
  simp only [Nat.cast_zero, mul_zero, cos_zero, one_pow] at he
  linarith

end Erdos1045.Box.Green
