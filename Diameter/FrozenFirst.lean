module

public import Diameter.Defs
public import Diameter.FrozenTrig
public import Diameter.BoxPower
import Diameter.BuildAfterSmallPositive

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real

/-- Sum of the three squared deviations from the average run length. -/
def runVariance (a b c : ℝ) : ℝ := ((a - b) ^ 2 + (b - c) ^ 2 + (c - a) ^ 2) / 3

theorem variance_bound {a b c d : ℝ} (hab : |a - b| ≤ d)
    (hbc : |b - c| ≤ d) (hca : |c - a| ≤ d) :
    runVariance a b c ≤ 2 * d ^ 2 / 3 := by
  have hd := (abs_nonneg _).trans hab
  have hs : |a - b| + |b - c| + |c - a| ≤ 2 * d := by
    simp only [abs_le] at hab hbc hca
    simp only [abs_eq_max_neg, max_def]
    split_ifs <;> linarith
  have h₁ := mul_le_mul_of_nonneg_left hab (abs_nonneg (a - b))
  have h₂ := mul_le_mul_of_nonneg_left hbc (abs_nonneg (b - c))
  have h₃ := mul_le_mul_of_nonneg_left hca (abs_nonneg (c - a))
  rw [← sq, sq_abs] at h₁ h₂ h₃
  unfold runVariance
  linarith only [h₁, h₂, h₃, mul_le_mul_of_nonneg_right hs hd]

theorem triple_cos {a b c t : ℝ} (ht : t * (a + b + c) = π) :
    3 - 2 * (cos (t * a) + cos (t * b) + cos (t * c)) ≤
      t ^ 2 * runVariance a b c := by
  have h₁ := cos_support (π / 3) (t * a)
  have h₂ := cos_support (π / 3) (t * b)
  have h₃ := cos_support (π / 3) (t * c)
  rw [cos_pi_div_three, ← ht] at h₁ h₂ h₃
  unfold runVariance
  linarith only [h₁, h₂, h₃]

theorem first_factor {n : ℕ} (hn : 128 ≤ n) :
    4 * Box.amplitude n ^ 2 / ((n : ℝ) * sin (π / n)) ^ 2 * (2 * π) ^ 2 ≤ 39.6 := by
  have hs := (sin_scale (n := n) (by exact_mod_cast hn)).1
  have h₀ := Box.amplitude_pos (n := n) (by omega)
  have ha := (amplitude_bounds hn).2
  have hp := Real.pi_lt_d4.le
  calc
    _ ≤ 4 * (1.571 : ℝ) ^ 2 / 3.14 ^ 2 * (2 * 3.1416) ^ 2 := by
      gcongr
    _ ≤ _ := by norm_num

variable {m a b c : ℕ} [NeZero m] {s : Fin (2 * m) → Bool}

/-- Size of the first coefficient multiplied by the order. -/
def scaledFirst (s : Fin (2 * m) → Bool) :=
  ((2 * m : ℕ) : ℝ) * ‖Box.coeff (Box.field s) 1‖

theorem first_sq (hm : 64 ≤ m) (hr : Word.Runs s a b) (habc : a + b + c = m) :
    scaledFirst s ^ 2 ≤ 39.6 * runVariance a b c := by
  have hn : 128 ≤ 2 * m := by omega
  have hn₀ : (0 : ℝ) < ((2 * m : ℕ) : ℝ) := by positivity
  have he : 2 * (π / ((2 * m : ℕ) : ℝ)) * ((a : ℝ) + b + c) = π := by
    rw [show (a : ℝ) + b + c = (m : ℝ) by exact_mod_cast habc]
    push_cast
    field_simp
  have hs := triple_cos he
  have hp := Box.power_runs hr habc (show Odd 1 from ⟨0, rfl⟩) (by omega)
  simp only [Box.wave, Box.angle, Nat.cast_one, one_mul, Int.cast_natCast] at hp
  unfold scaledFirst
  rw [mul_pow, ← Box.power_eq_coeff, hp]
  let N : ℝ := ((2 * m : ℕ) : ℝ)
  let V := runVariance (a : ℝ) b c
  have hV : 0 ≤ V := by unfold V runVariance; positivity
  calc
    _ ≤ N ^ 2 * (4 * Box.amplitude (2 * m) ^ 2 / (N ^ 2 * sin (π / N) ^ 2) *
        ((2 * (π / N)) ^ 2 * V)) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hs
        (div_nonneg (by positivity) (by positivity))) (sq_nonneg _)
    _ = (4 * Box.amplitude (2 * m) ^ 2 / (N * sin (π / N)) ^ 2 * (2 * π) ^ 2) * V := by
      have hN : 0 < N := hn₀
      have hsin : 0 < sin (π / N) := by
        simpa [Box.angle, N] using Box.sin_angle_pos (l := 1) (n := 2 * m) (by omega) (by omega)
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (first_factor hn) hV

theorem first_scaled_bound (hm : 64 ≤ m) (hr : Word.Runs s a b)
    (habc : a + b + c = m) {d : ℝ} (hd : 0 ≤ d)
    (hab : |(a : ℝ) - b| ≤ d) (hbc : |(b : ℝ) - c| ≤ d) (hca : |(c : ℝ) - a| ≤ d) :
    scaledFirst s ≤ 5.14 * d := by
  apply le_of_sq_le_sq _ (by positivity)
  linarith only [first_sq hm hr habc, variance_bound hab hbc hca, sq_nonneg d]

theorem balanced_first (hm : 64 ≤ m) (h : Word.Balanced s) :
    √2 * scaledFirst s ≤ 7.3 := by
  obtain ⟨a, b, c, ⟨_, _, _, hs, h₁, h₂, h₃, h₄, h₅, h₆⟩, hr⟩ := h
  have hp {i j : ℕ} (hi : i ≤ j + 1) (hj : j ≤ i + 1) : |(i : ℝ) - j| ≤ 1 := by
    have hi' : (i : ℝ) ≤ j + 1 := by exact_mod_cast hi
    have hj' : (j : ℝ) ≤ i + 1 := by exact_mod_cast hj
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  have hd := first_scaled_bound hm hr hs (by norm_num : (0 : ℝ) ≤ 1)
    (hp h₁ h₂) (hp h₅ h₆) (hp h₄ h₃)
  have hroot : √2 ≤ 1.415 := Real.sqrt_le_iff.mpr (by norm_num)
  exact (mul_le_mul hroot hd (by unfold scaledFirst; positivity) (by norm_num)).trans (by norm_num)

/-- Threshold 27 needs one short move to a triple of spread three, or two to a
balanced triple. No assumption about a threshold at 13 is used. -/
theorem near_first (hm : 64 ≤ m)
    (h : ∃ t : Fin (2 * m) → Bool,
      ((∃ a b c : ℕ, Word.Runs t a b ∧ a + b + c = m ∧ |(a : ℝ) - b| ≤ 3 ∧
        |(b : ℝ) - c| ≤ 3 ∧ |(c : ℝ) - a| ≤ 3) ∧ scaledFirst s ≤ scaledFirst t + 1.65) ∨
      (Word.Balanced t ∧ scaledFirst s ≤ scaledFirst t + 3.3)) :
    √2 * scaledFirst s ≤ 25 := by
  have hroot : √2 ≤ 1.415 := Real.sqrt_le_iff.mpr (by norm_num)
  obtain ⟨t, ⟨⟨a, b, c, h₁, h₂, h₃, h₄, h₅⟩, ht⟩ | ⟨hb, ht⟩⟩ := h
  · have hd := first_scaled_bound hm h₁ h₂ (by norm_num) h₃ h₄ h₅
    have hh := mul_le_mul_of_nonneg_right hroot (show 0 ≤ scaledFirst s by
      unfold scaledFirst; positivity)
    linarith only [hh, ht, hd]
  · linarith only [balanced_first hm hb, hroot,
      mul_le_mul_of_nonneg_left ht (Real.sqrt_nonneg 2)]

end Erdos1045.Frozen
