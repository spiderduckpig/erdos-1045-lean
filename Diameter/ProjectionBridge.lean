module

public import Diameter.ProjectionHigh
public import Diameter.OddBridgeSpectrum

/-!
# Uniform spectral certificate for both parities

These tests use the quarter-length prefix with coefficient 3/2. The
spectral margin in `Spectrum` is unnormalized, so 0.14 n is the margin
0.28 after multiplying by 2/n.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

variable {n l : ℕ} [NeZero n]

abbrev omegaQuarter (n : ℕ) : ℕ → ℝ := shortWeight n (n/4) (fun _ => 1.5)

theorem first (hn : 1024 ≤ n) : 0.18 * n < H n (omegaQuarter n) 1 := (low hn).1

theorem weight_sum (hn : 1024 ≤ n) :
    ∑ j ∈ layers n, omegaQuarter n j < 0.32 * n := by
  have h := first hn
  rw [H_one, sum_sub_distrib, sum_weights (by omega)] at h
  linarith

theorem even_negative (hn : 1024 ≤ n) (hl : 2 ≤ l) (hl' : l ≤ n/2) (he : Even l) :
    H n (omegaQuarter n) l < 0 := by
  by_cases h : l = 2
  · subst l; exact (low hn).2.1
  exact high_even hn (by obtain ⟨k,hk⟩ := he; omega) hl' he

theorem odd_upper (hn : 1024 ≤ n) (hl : 2 ≤ l) (hl' : l ≤ n/2) (ho : Odd l) :
    H n (omegaQuarter n) l < 0.04 * n := by
  by_cases h : l = 3
  · subst l; exact (low hn).2.2.1
  by_cases h' : l = 5
  · subst l; exact (low hn).2.2.2.2
  exact high hn (by obtain ⟨k,hk⟩ := ho; omega) hl'

/-- Odd modes retain at least half their energy at maximum separation, and
all of it for an even number of vertices. -/
theorem last_odd (_hn : 2 ≤ n) (hl : 0 < l) (hl' : l ≤ n/2) (ho : Odd l) :
    1/2 ≤ Q n (n/2) l ∧ (Even n → 1 ≤ Q n (n/2) l) := by
  let u := if 2*(n/2) = n then (0:ℝ) else angle n l / 2
  have hn₀ : (n:ℝ) ≠ 0 := NeZero.ne _
  have he : angle n (n/2*l) = l * π/2 - u := by
    rw [angle_mul]
    unfold u
    split
    · rename_i he
      have he' : (2:ℝ)*((n/2:ℕ):ℝ) = n := by exact_mod_cast he
      rw [angle, sub_zero]
      field_simp
      linarith only [he']
    · have he' : (2:ℝ)*((n/2:ℕ):ℝ) + 1 = n := by
        exact_mod_cast (show 2*(n/2) + 1 = n by omega)
      rw [angle]
      field_simp
      linarith only [he']
  have ht : sin (angle n (n/2*l))^2 = cos u ^ 2 := by
    obtain ⟨q,hq⟩ := ho
    have hq' : (l:ℝ) = 2*q+1 := by exact_mod_cast hq
    rw [he, hq', show (2*(q:ℝ)+1)*π/2-u = (π/2-u)+q*π by ring,
      sin_add_nat_mul_pi, sin_pi_div_two_sub, mul_pow, ← pow_mul, mul_comm q, pow_mul]
    norm_num
  have hsin := sin_angle_pos (n := n) (show 0 < n/2 by omega) le_rfl
  have hcmp : cos u ^ 2 ≤ Q n (n/2) l := by
    rw [Q, div_pow, ht]
    exact le_div_self (sq_nonneg _) (pow_pos hsin 2)
      (pow_le_one₀ hsin.le (sin_le_one _))
  have heven : Even n → u = 0 := by
    rintro ⟨q,hq⟩
    unfold u
    rw [ite_eq_left (by omega)]
  refine ⟨le_trans ?_ hcmp, fun he => le_trans ?_ hcmp⟩
  · have hc : 0 ≤ cos (2*u) := by
      apply cos_nonneg_of_mem_Icc
      unfold u
      split <;> constructor <;> linarith [angle_pos (n := n) hl, angle_le hl', pi_pos]
    rw [cos_two_mul] at hc
    linarith
  · rw [heven he, cos_zero, one_pow]

/-- A common spectral bound with the stronger even-order gap. -/
theorem spectrum (hn : 1024 ≤ n) {G : ℝ} (hG : 0 ≤ G) (hG' : G ≤ 0.14 * n)
    (hp : G ≤ 0.10 * n ∨ Even n) : Spectrum n (omegaQuarter n) G := by
  have hn' : 1024 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ := first hn
  have hpos : 0 ≤ H n (omegaQuarter n) 1 - G := by linarith
  refine ⟨hG, by linarith, ?_⟩
  intro l hl
  obtain ⟨hl, hl'⟩ := mem_Icc.mp hl
  rcases Nat.even_or_odd l with he | ho
  · exact (even_negative hn hl hl' he).le.trans (mul_nonneg hpos (sq_nonneg _))
  have hb := odd_upper hn hl hl' ho
  have hq := last_odd (by omega : 2 ≤ n) (by omega) hl' ho
  rcases hp with h | h
  · exact le_trans (by linarith) (mul_le_mul_of_nonneg_left hq.1 hpos)
  · exact le_trans (by linarith) (mul_le_mul_of_nonneg_left (hq.2 h) hpos)

theorem spectrum_zero (hn : 1024 ≤ n) : Spectrum n (omegaQuarter n) 0 :=
  spectrum hn le_rfl (by positivity) (.inl (by positivity))

theorem spectrum_even (hn : 1024 ≤ n) (he : Even n) :
    Spectrum n (omegaQuarter n) (0.14 * n) :=
  spectrum hn (by positivity) le_rfl (.inr he)

end Erdos1045.Projection.Bridge
