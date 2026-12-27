module

public import Diameter.ProjectionMiddleTrig

/-!
# The uniform spectral certificate starting at order 256

At orders congruent to two modulo four the even Dirichlet kernels at
the cutoff vanish. This allows the larger even-order gap on the fifth
harmonic without a numerical subdivision.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection.Bridge

open Real Finset Perimeter OddCase

variable {n l : ℕ} [NeZero n]

theorem dir_even_zero (hn : 4*(n/4)+2 = n) (he : Even l) :
    dir n (n/4) l = 0 := by
  have h : 4*((n/4:ℕ):ℝ)+2 = n := by exact_mod_cast hn
  have ht : shift n l = 0 := by
    rw [shift, show 2*((n/4:ℕ):ℝ)+1-(n:ℝ)/2 = 0 by linarith, zero_mul]
  obtain ⟨q, rfl⟩ := he
  rw [dir, shift_eq, ht, zero_add, show ((q+q:ℕ):ℝ)*π/2 = q*π by push_cast; ring,
    sin_nat_mul_pi, zero_div]

theorem low_mid (hn : 256 ≤ n) :
    0.178 * n < coeff n 1.5 1 ∧ 0.18 * n - 1/2 < coeff n 1.5 1 ∧
    coeff n 1.5 2 < 0 ∧ coeff n 1.5 3 < 0.038 * n ∧ coeff n 1.5 4 < 0 ∧
    coeff n 1.5 5 < 0.05 * n ∧ (Even n → coeff n 1.5 5 < 0.038 * n) := by
  have h : 4 ≤ n := by omega
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hlo := quarter_low n
  have hhi := quarter_high n
  have h₁ := dir_one_lower_mid hn
  obtain ⟨h₂,h₂'⟩ := abs_le.mp (dir_even (n := n) (by decide : 0 < 2) (by omega) (by decide))
  obtain ⟨h₃,h₃'⟩ := abs_le.mp (short_dir_abs_mid hn (by decide : 0 < 3) (by decide)
    (by norm_num : (0:ℝ) ≤ 0.107) (by norm_num))
  obtain ⟨h₄,h₄'⟩ := abs_le.mp (dir_even (n := n) (by decide : 0 < 4) (by omega) (by decide))
  have h₅ := (abs_le.mp (short_dir_abs_mid hn (by decide : 0 < 5) (by decide)
    (by norm_num : (0:ℝ) ≤ 0.064) (by norm_num))).2
  have a := tailQ_zero n
  have b := tailQ_one h
  have c := tailQ_step (l := 0) h (by omega)
  have d := tailQ_step (l := 1) h (by omega)
  have e := tailQ_step (l := 2) h (by omega)
  have f := tailQ_step (l := 3) h (by omega)
  norm_num at c d e f
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  case refine_7 =>
    rintro ⟨k,hk⟩
    rw [coeff_formula h _ (by decide) (by omega)]
    by_cases he : 4*(n/4)+2 = n
    · have he₂ := dir_even_zero (l := 2) he (by decide)
      have he₄ := dir_even_zero (l := 4) he (by decide)
      have he' : 4*((n/4:ℕ):ℝ)+2 = n := by exact_mod_cast he
      linarith
    · have he' : 4*((n/4:ℕ):ℝ) = n := by
        exact_mod_cast (show 4*(n/4) = n by omega)
      linarith
  all_goals
    rw [coeff_formula h _ (by decide) (by omega)]
    linarith

theorem high_even_mid (hn : 256 ≤ n) (hl : 4 ≤ l) (hl' : l ≤ n/2) (he : Even l) :
    coeff n 1.5 l < 0 := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := sin_angle_pos (n := n) (by omega : 0 < l) hl'
  have hm := (small_sine_mid hn (by decide : 0 < 4) (by decide)).trans
    (mul_le_mul_of_nonneg_left (grid_mono (by decide : 0 < 4) hl' hl) (Nat.cast_nonneg _))
  push_cast at hm
  have h₀ : 1/sin (angle n l) ≤ 2*((n:ℝ)/25) := by
    rw [div_le_iff₀ hs]
    linarith only [hm]
  have hcut := (abs_le.mp (dir_even (by omega : 0 < l) hl' he)).2
  have hu := weighted_cs (L := 1/2) (by omega) (by omega) hl' (by positivity) h₀
    (by linarith only [hcut])
  linarith only [hn', tail_mass_mid hn, hu, coeff_tail (by omega : 4 ≤ n) (by omega) hl']

theorem high_mid (hn : 256 ≤ n) (hl : 6 ≤ l) (hl' : l ≤ n/2) :
    coeff n 1.5 l < 0.038*n := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have hs := sin_angle_pos (n := n) (by omega : 0 < l) hl'
  have hm := (small_sine_mid hn (by decide : 0 < 6) (by decide)).trans
    (mul_le_mul_of_nonneg_left (grid_mono (by decide : 0 < 6) hl' hl) (Nat.cast_nonneg _))
  push_cast at hm
  have h₀ : 1/sin (angle n l) ≤ 2*((n:ℝ)/37) := by
    rw [div_le_iff₀ hs]
    linarith only [hm]
  have hcut := (abs_le.mp (dir_abs (by omega : 0 < l) hl' (n/4))).2.trans h₀
  have hu := weighted_cs (by omega) (by omega) hl' (by positivity) h₀ hcut
  linarith only [hn', tail_mass_mid hn, hu, coeff_tail (by omega : 4 ≤ n) (by omega) hl']

theorem first_mid (hn : 256 ≤ n) : 0.178 * n < H n (omegaQuarter n) 1 := (low_mid hn).1

theorem weight_sum_mid (hn : 256 ≤ n) :
    ∑ j ∈ layers n, omegaQuarter n j < 0.32 * n := by
  have h : 0.18 * n - 1/2 < H n (omegaQuarter n) 1 := (low_mid hn).2.1
  rw [H_one, sum_sub_distrib, sum_weights (by omega)] at h
  linarith

theorem even_negative_mid (hn : 256 ≤ n) (hl : 2 ≤ l) (hl' : l ≤ n/2) (he : Even l) :
    H n (omegaQuarter n) l < 0 := by
  by_cases h : l = 2
  · subst l; exact (low_mid hn).2.2.1
  exact high_even_mid hn (by obtain ⟨k,hk⟩ := he; omega) hl' he

theorem odd_upper_mid (hn : 256 ≤ n) (hl : 2 ≤ l) (hl' : l ≤ n/2) (ho : Odd l) :
    H n (omegaQuarter n) l < 0.05 * n ∧
    (Even n → H n (omegaQuarter n) l < 0.038 * n) := by
  have expand (hh : H n (omegaQuarter n) l < 0.038*n) :
      H n (omegaQuarter n) l < 0.05 * n ∧
      (Even n → H n (omegaQuarter n) l < 0.038 * n) :=
    ⟨by linarith [Nat.cast_nonneg (α := ℝ) n], fun _ => hh⟩
  by_cases h : l = 3
  · subst l; exact expand (low_mid hn).2.2.2.1
  by_cases h' : l = 5
  · subst l; exact (low_mid hn).2.2.2.2.2
  exact expand (high_mid hn (by obtain ⟨k,hk⟩ := ho; omega) hl')

/-- A common spectral bound with the stronger even-order gap. -/
theorem spectrum_mid (hn : 256 ≤ n) {G : ℝ} (hG : 0 ≤ G) (hG' : G ≤ 0.14 * n)
    (hp : G ≤ 0.078 * n ∨ Even n) : Spectrum n (omegaQuarter n) G := by
  have hn' : 256 ≤ (n:ℝ) := by exact_mod_cast hn
  have h₁ := first_mid hn
  have hpos : 0 ≤ H n (omegaQuarter n) 1 - G := by linarith
  refine ⟨hG, by linarith, ?_⟩
  intro l hl
  obtain ⟨hl, hl'⟩ := mem_Icc.mp hl
  rcases Nat.even_or_odd l with he | ho
  · exact (even_negative_mid hn hl hl' he).le.trans (mul_nonneg hpos (sq_nonneg _))
  have hb := odd_upper_mid hn hl hl' ho
  have hq := last_odd (by omega : 2 ≤ n) (by omega) hl' ho
  rcases hp with h | h
  · exact le_trans (by linarith [hb.1]) (mul_le_mul_of_nonneg_left hq.1 hpos)
  · exact le_trans (by linarith [hb.2 h]) (mul_le_mul_of_nonneg_left (hq.2 h) hpos)

theorem spectrum_zero_mid (hn : 256 ≤ n) : Spectrum n (omegaQuarter n) 0 :=
  spectrum_mid hn le_rfl (by positivity) (.inl (by positivity))

theorem spectrum_even_mid (hn : 256 ≤ n) (he : Even n) :
    Spectrum n (omegaQuarter n) (0.14 * n) :=
  spectrum_mid hn (by positivity) le_rfl (.inr he)

end Erdos1045.Projection.Bridge
