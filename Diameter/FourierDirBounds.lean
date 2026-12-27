module

public import Diameter.FourierSine

/-!
# Signed kernel and longest-chord bounds from the sine grid
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral.Grid

open Real Perimeter OddCase Projection.Bridge

variable {n l : ℕ} [NeZero n]

private theorem ratio_bounds (hl : 0 < l) (hl' : l ≤ n/2) (hb : 0 < bot n l) :
    (lo n l : ℝ) ≤ sc * sin (angle n (foldIndex n (t n*l))) / sin (angle n l) ∧
    sc * sin (angle n (foldIndex n (t n*l))) / sin (angle n l) ≤ (hi n l : ℝ) := by
  have hp := sin_angle_pos hl hl'
  obtain ⟨hn₁,hn₂⟩ := folding n (t n*l)
  obtain ⟨hd₁,hd₂⟩ := sin_small_index hl'
  have htop : 0 < top n l := by unfold top; omega
  have hbot' : 0 < (bot n l : ℝ) := by exact_mod_cast hb
  have htop' : 0 < (top n l : ℝ) := by exact_mod_cast htop
  have hlo : (lo n l : ℝ) * top n l ≤ sc * (bot n (t n*l) : ℝ) := by
    have h := (div_bounds (sc * bot n (t n*l)) (top n l) htop).1
    rw [Nat.cast_mul, le_div_iff₀ htop'] at h
    exact h
  have hhi : (sc : ℝ) * top n (t n*l) ≤ (hi n l : ℝ) * bot n l := by
    have h := (div_bounds (sc * top n (t n*l)) (bot n l) hb).2
    rw [Nat.cast_mul, div_lt_iff₀ hbot'] at h
    rw [hi, Nat.cast_add, Nat.cast_one]
    exact h.le
  rw [le_div_iff₀ hp, div_le_iff₀ hp]
  constructor
  · apply le_of_mul_le_mul_left _ sc_pos
    calc
      _ = (lo n l : ℝ) * (sc * sin (angle n l)) := by ring
      _ ≤ (lo n l : ℝ) * top n l := mul_le_mul_of_nonneg_left hd₂ (by positivity)
      _ ≤ (sc : ℝ) * bot n (t n*l) := hlo
      _ ≤ _ := mul_le_mul_of_nonneg_left hn₁ sc_pos.le
  · apply le_of_mul_le_mul_left _ sc_pos
    calc
      _ ≤ (sc : ℝ) * top n (t n*l) := mul_le_mul_of_nonneg_left hn₂ sc_pos.le
      _ ≤ (hi n l : ℝ) * bot n l := hhi
      _ ≤ (hi n l : ℝ) * (sc * sin (angle n l)) := mul_le_mul_of_nonneg_left hd₁ (by positivity)
      _ = _ := by ring

theorem dir_bounds (hl : 0 < l) (hl' : l ≤ n/2) (hb : 0 < bot n l) :
    (lowP n l : ℝ) - lowN n l ≤ sc * dir n (n/4) l ∧
      sc * dir n (n/4) l ≤ (upP n l : ℝ) - upN n l := by
  have he : (2 * ((n/4:ℕ) : ℝ) + 1) * angle n l = angle n (t n*l) := by
    rw [Projection.Bridge.angle_mul, t]
    push_cast
    rfl
  have h := ratio_bounds hl hl' hb
  rw [dir, he, sin_fold, ← mul_div_assoc]
  by_cases hp : t n*l/n%2 = 0
  · simpa only [lowP, lowN, upP, upN, pos, beq_iff_eq, hp, ite_true,
      Nat.cast_zero, sub_zero] using h
  · simp only [lowP, lowN, upP, upN, pos, beq_iff_eq, hp, ite_false, Nat.cast_zero, zero_sub,
      mul_neg, neg_div, neg_le_neg_iff]
    exact ⟨h.2, h.1⟩

theorem longest_bound (hn : 4 ≤ n) (l : ℕ) :
    (bot n (n/2*l) : ℝ)^2 ≤ (sc : ℝ)^2 * Q n (n/2) l := by
  have hp := sin_angle_pos (n := n) (by omega : 0 < n/2) (le_refl _)
  have hh := pow_le_pow_left₀ (Nat.cast_nonneg _) (bot_le_abs n (n/2*l)) 2
  rw [mul_pow, sq_abs] at hh
  apply hh.trans
  rw [Q, div_pow]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  exact le_div_self (sq_nonneg _) (sq_pos_of_pos hp) (Real.sin_sq_le_one _)

end Erdos1045.Spectral.Grid
