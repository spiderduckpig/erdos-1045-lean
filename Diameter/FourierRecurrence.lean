module

public import Diameter.FourierScale
public import Diameter.OddBridgeSpectrum

/-!
# Soundness of the scalar spectral recurrence

Each step propagates upper bounds on the tail sum and its first difference.
Only the lower Dirichlet estimate is used for propagation. The upper estimate
is used for the current residual, before passing to the next frequency.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral.Grid

open Finset OddCase Projection.Bridge

variable {n l a b da db : ℕ} [NeZero n]

theorem checked_bound (hn : 4 ≤ n) (hl : 0 < l) (hl' : l ≤ n/2) (hb : 0 < bot n l)
    (h₁ : 0 < bot n 1) (hc : cost n ≤ rhs n)
    (ht : sc * tailQ n l ≤ (a : ℝ) - b) (h : checkAt n l a b = true) :
    H n (prefixW n) l ≤ (H n (prefixW n) 1 - margin n) * Q n (n/2) l := by
  rw [checkAt, decide_eq_true_eq] at h
  have hi := (Nat.cast_le (α := ℝ)).mpr h
  simp only [Nat.cast_mul, Nat.cast_pow, Nat.cast_add, Nat.cast_ofNat] at hi
  have hp := first_margin hn h₁ hc
  have hu := (dir_bounds hl hl' hb).2
  have hm := mul_le_mul (scale_margin hn h₁ hc) (longest_bound hn l) (sq_nonneg _)
    (mul_nonneg (scale_pos hn).le (sub_nonneg.mpr hp))
  have hhigh : (scale n : ℝ) * H n (prefixW n) l ≤
      (4 * (cq n : ℝ) * a + cp n * (upP n l : ℝ)) -
        (4 * (cq n : ℝ) * b + cp n * ((t n : ℝ) * sc + upN n l)) := by
    rw [scale_coeff hn hl hl']
    linarith only [mul_le_mul_of_nonneg_left ht (show 0 ≤ 4 * (cq n : ℝ) by positivity),
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (cp n))]
  apply le_of_mul_le_mul_left _ (scale_pos hn)
  apply le_of_mul_le_mul_right _ (sq_pos_of_pos sc_pos)
  linarith only [hi,hm,mul_le_mul_of_nonneg_right hhigh (sq_nonneg (sc : ℝ))]

private theorem next_difference (hn : 4 ≤ n) (hl : 0 < l) (hl' : l ≤ n/2) (hb : 0 < bot n l)
    (hd : sc * (tailQ n l - tailQ n (l-1)) ≤ (da : ℝ) - db) :
    sc * (tailQ n (l+1) - tailQ n l) ≤
      ((da + lowN n l : ℕ) : ℝ) - ((db + lowP n l : ℕ) : ℝ) := by
  have hs := tailQ_step (l := l-1) hn (by omega)
  rw [show l-1+2 = l+1 by omega, show l-1+1 = l by omega] at hs
  have hh := congrArg (fun x : ℝ ↦ (sc : ℝ) * x) hs
  rw [Nat.cast_add, Nat.cast_add]
  linarith only [hd, hh, (dir_bounds hl hl' hb).1]

theorem run_sound (hn : 4 ≤ n) (h₁ : 0 < bot n 1) (hc : cost n ≤ rhs n)
    {k : ℕ} (hl : 0 < l) (hl' : l + k ≤ n/2) (hb : 0 < bot n l)
    (ht : sc * tailQ n l ≤ (a : ℝ) - b)
    (hd : sc * (tailQ n l - tailQ n (l-1)) ≤ (da : ℝ) - db)
    (hr : run n l a b da db k = true) :
    ∀ j, l < j → j ≤ l+k →
      H n (prefixW n) j ≤ (H n (prefixW n) 1 - margin n) * Q n (n/2) j := by
  induction k generalizing l a b da db with
  | zero => intro j hj hj'; omega
  | succ k ih =>
    simp only [run, Bool.and_eq_true, decide_eq_true_eq] at hr
    obtain ⟨⟨hb',hc'⟩,hr'⟩ := hr
    have hd' := next_difference hn hl (by omega) hb hd
    have ht' : sc * tailQ n (l+1) ≤
        ((a + (da + lowN n l) : ℕ) : ℝ) - ((b + (db + lowP n l) : ℕ) : ℝ) := by
      rw [Nat.cast_add, Nat.cast_add b]
      linarith only [ht,hd']
    intro j hj hj'
    rcases Nat.eq_or_lt_of_le (show l+1 ≤ j by omega) with he|he
    · rw [← he]
      exact checked_bound hn (by omega) (by omega) hb' h₁ hc ht' hc'
    exact ih (by omega) (by omega) hb' ht' hd' hr' j he (by omega)

theorem test_sound (hn : 4 ≤ n) (h : test n = true) :
    Spectrum n (prefixW n) (margin n) ∧
    (Even n → ∑ j ∈ Perimeter.layers n, prefixW n j < 0.32 * (n : ℝ)) := by
  simp only [test, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨hc,h₁⟩,hw⟩,hr⟩ := h
  refine ⟨⟨margin_nonneg n, first_margin hn h₁ hc, ?_⟩, fun he ↦ short_mass hn h₁ he hw⟩
  intro j hj
  obtain ⟨hj,hj'⟩ := mem_Icc.mp hj
  have ht : sc * tailQ n 1 ≤ (first n : ℝ) - (0:ℕ) := by
    rw [first_eq hn, Nat.cast_zero, sub_zero]
  have hd : sc * (tailQ n 1 - tailQ n (1-1)) ≤ (first n : ℝ) - (0:ℕ) := by
    simpa only [Nat.sub_self, tailQ_zero, sub_zero] using ht
  exact run_sound hn h₁ hc (by decide) (by omega) h₁ ht hd hr j (by omega) (by omega)

end Erdos1045.Spectral.Grid
