module

public import Diameter.TailChord
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Real Finset Spectral Tail

variable {n m k : ℕ}

/-- Comparing the shorter walk in the half-period to the regular chord. -/
theorem quarter_sine (hn : 1 < n) (hk : 2 * k ≤ n) (hu : 4 * m ≤ n) (hm : m ≤ k) :
    m * sine n 1 ≤ 1.111 * sine n k := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hm' : (m : ℝ) ≤ k := by exact_mod_cast hm
  have hk' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hk
  have hu' : 4 * (m : ℝ) ≤ n := by exact_mod_cast hu
  let u := 4 * (m : ℝ) / n
  have h₀ : 0 ≤ u := by unfold u; positivity
  have h₁ : u ≤ 1 := (div_le_one hn').mpr hu'
  have hq : π / 4 ∈ Set.Icc (0 : ℝ) π :=
    ⟨by positivity, by linarith only [pi_pos]⟩
  have hs := strictConcaveOn_sin_Icc.concaveOn.2 ⟨le_rfl, pi_pos.le⟩ hq
    (sub_nonneg.mpr h₁) h₀ (by ring)
  simp only [smul_eq_mul, sin_zero, sin_pi_div_four, mul_zero, zero_add] at hs
  have h₂ : π / 4 ≤ 1.111 * (√2 / 2) := by
    have hl : (1.414 : ℝ) ≤ √2 := by
      nlinarith only [sq_sqrt (show (0 : ℝ) ≤ 2 by norm_num), sqrt_nonneg (2 : ℝ)]
    linarith only [hl, pi_lt_d4]
  have h₃ : sin (u * (π / 4)) ≤ sine n k := by
    rw [show u * (π / 4) = π * m / n by unfold u; ring, sine]
    apply sin_le_sin_of_le_of_le_pi_div_two
    · linarith only [pi_pos, show 0 ≤ π * m / (n : ℝ) by positivity]
    · rw [div_le_iff₀ hn']
      linarith only [mul_le_mul_of_nonneg_left hk' pi_pos.le]
    · gcongr
  calc
    m * sine n 1 ≤ (m : ℝ) * (π * 1 / n) := by
      unfold sine
      rw [Nat.cast_one]
      exact mul_le_mul_of_nonneg_left (sin_le (by positivity)) (by positivity)
    _ = u * (π / 4) := by unfold u; ring
    _ ≤ u * (1.111 * (√2 / 2)) := mul_le_mul_of_nonneg_left h₂ h₀
    _ ≤ 1.111 * sine n k := by linarith only [hs, h₃]

variable [NeZero n] {z : ZMod n → ℂ} {P A U : ℝ}

theorem chord_length (z : ZMod n → ℂ) (i : ZMod n) (hk : 0 < k) (hkn : k < n) :
    ‖z (i+k) - z i‖ = ‖chord z k i‖ * (2 * sine n k) := by
  have he : w (i + (k : ZMod n)) - w i = w i * (w (k : ZMod n) - 1) := by
    rw [w_add]; ring
  rw [← chord_mul z k i, norm_mul, he, norm_mul, norm_w, one_mul, w_natCast_sub_one]
  simp only [norm_mul, norm_phase, Complex.norm_I, mul_one,
    Complex.norm_of_nonneg (sine_pos hk hkn).le]
  norm_num

theorem walk_bound (hn : 1 < n) (he : ∀ i, n * ‖chord z 1 i‖ ≤ U)
    (i : ZMod n) (k : ℕ) : n * ‖z (i+k) - z i‖ ≤ k * (U * (2 * sine n 1)) := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := mul_le_mul_of_nonneg_right (he (i+k))
      (show 0 ≤ 2 * sine n 1 from mul_nonneg (by norm_num) (sine_pos (by decide) hn).le)
    have heq := chord_length z (i+k) (by decide : 0 < 1) hn
    simp only [Nat.cast_one] at heq
    rw [Nat.cast_succ, Nat.cast_succ, ← add_assoc]
    apply (mul_le_mul_of_nonneg_left (norm_sub_le_norm_sub_add_norm_sub _ (z (i+k)) _)
      (Nat.cast_nonneg n)).trans
    rw [heq]
    linarith only [ih, h]

theorem period_walk (h : n = 2 * m) (hn : 1 < n)
    (hz : ∀ i, z (i + m) = z i) (he : ∀ i, n * ‖chord z 1 i‖ ≤ U)
    (hu : 0 ≤ U) (hk : 2 * k ≤ n) (i : ZMod n) :
    n * ‖chord z k i‖ ≤ 1.111 * U := by
  by_cases hk₀ : k = 0
  · simp only [hk₀, Nat.cast_zero, chord_zero, norm_zero, mul_zero]
    positivity
  let l := min k (m-k)
  have hw : n * ‖z (i+k) - z i‖ ≤ l * (U * (2 * sine n 1)) := by
    unfold l
    rcases le_total k (m-k) with le | le
    · rw [min_eq_left le]
      exact walk_bound hn he i k
    · rw [min_eq_right le, norm_sub_rev]
      have hw := walk_bound hn he (i+k) (m-k)
      rw [add_assoc, ← Nat.cast_add, Nat.add_sub_of_le (by omega), hz] at hw
      exact hw
  have hs := quarter_sine (m := l) hn hk (by unfold l; omega) (by unfold l; omega)
  rw [chord_length z i (by omega) (by omega)] at hw
  have hp := sine_pos (show 0 < k by omega) (show k < n by omega)
  apply le_of_mul_le_mul_right _ hp
  linarith only [hw, mul_le_mul_of_nonneg_left hs hu]

/-- The two edge components are perpendicular. The shorter path in the
half-period incurs a factor of at most π/(2√2). -/
theorem center_peak (h : n = 2 * m) (hn : 1 < n)
    (hz : ∀ i, z (i + m) = z i)
    (hp : ∀ i, |edgeReal z i| ≤ √2 * P) (hq : ∀ i, |edgeImag z i| ≤ A)
    (a i : ZMod n) :
    n * ‖chord z a i‖ ≤ 1.111 * √(A^2 + 2 * P^2) := by
  have he (j : ZMod n) : n * ‖chord z 1 j‖ ≤ √(A^2 + 2 * P^2) := by
    have hj := pow_le_pow_left₀ (abs_nonneg _) (hp j) 2
    have hj' := pow_le_pow_left₀ (abs_nonneg _) (hq j) 2
    rw [sq_abs, edgeReal, mul_pow (√2), sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at hj
    rw [sq_abs, edgeImag] at hj'
    apply (le_sqrt (by positivity) (by positivity)).mpr
    rw [mul_pow, Complex.sq_norm, Complex.normSq_apply]
    linarith only [hj, hj']
  have base {k : ℕ} := period_walk (k := k) h hn hz he (sqrt_nonneg _)
  by_cases ha : 2 * a.val ≤ n
  · simpa only [ZMod.natCast_zmod_val] using base ha i
  · let : NeZero a := ⟨by intro e; simp [e] at ha⟩
    have ha' : 2 * (-a).val ≤ n := by rw [ZMod.val_neg_of_ne_zero]; omega
    rw [← chord_reverse z a i]
    simpa only [ZMod.natCast_zmod_val] using base ha' (i+a)

end Erdos1045.Filters
