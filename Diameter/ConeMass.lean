module

public import Diameter.ConeBudget
public import Diameter.OddBridgeEven
import Diameter.BuildAfterFourierQuadratic

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter OddCase

private theorem sum_sin_sq (r : ℕ) (a : ℝ) :
    4 * sin a * (∑ j ∈ Icc 1 r, sin (j * a) ^ 2) =
    (2 * r + 1) * sin a - sin ((2 * r + 1) * a) := by
  induction r with
  | zero => simp
  | succ r ih =>
    rw [sum_Icc_succ_top (by omega), mul_add, ih, Nat.cast_succ]
    have hs (x : ℝ) : sin (x + a) - sin (x - a) = 2 * cos x * sin a := by
      rw [sin_add, sin_sub]
      ring
    have ht := hs (2 * ((r + 1 : ℝ) * a))
    rw [show 2 * (((r : ℝ) + 1) * a) + a = (2 * (r + 1 : ℝ) + 1) * a by ring,
      show 2 * (((r : ℝ) + 1) * a) - a = (2 * (r : ℝ) + 1) * a by ring,
      cos_two_mul_eq_one_sub] at ht
    linarith only [ht]

variable {n r : ℕ} [NeZero n] {c β p : ℕ → ℝ}

private theorem sin_quarter (hn : 128 ≤ n) (he : Even n) :
    (∑ j ∈ Icc 1 (n / 4), sin (angle n j) ^ 2) ≤
      ((n / 4 : ℕ) : ℝ) / 2 + 1 / 4 - 0.0795 * n := by
  let a := π / n
  let r := n / 4
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by positivity
  have hπ : (n : ℝ) * a = π := by unfold a; field_simp
  have hp : 0 < a := by unfold a; positivity
  have hp' : a ≤ 0.025 :=
    (div_le_iff₀ hn₀).mpr (by linarith only [hn', pi_lt_d2])
  have hs : 0 < sin a := OddCase.sin_pi_div_pos (by omega)
  have hr : (2 * (r : ℝ) + 1) * a = π / 2 ∨ (2 * (r : ℝ) + 1) * a = π / 2 + a := by
    have hev := Nat.even_iff.mp he
    have hr' : 4 * r + 2 = n ∨ 4 * r = n := by unfold r; omega
    rcases hr' with h|h
    · have hr'' : 4 * (r : ℝ) + 2 = n := by exact_mod_cast h
      left
      linarith only [hπ, congrArg (· * a) hr'']
    · have hr'' : 4 * (r : ℝ) = n := by exact_mod_cast h
      right
      linarith only [hπ, congrArg (· * a) hr'']
  have hc : 0.9996 ≤ sin ((2 * (r : ℝ) + 1) * a) := by
    rcases hr with h|h
    · rw [h, sin_pi_div_two]; norm_num
    · rw [h, sin_add, sin_pi_div_two, cos_pi_div_two, zero_mul, add_zero, one_mul]
      nlinarith only [one_sub_sq_div_two_le_cos (x := a),
        (sq_le_sq₀ hp.le (by norm_num)).mpr hp']
  have hs' := mul_le_mul_of_nonneg_left (Real.sin_le hp.le) hn₀.le
  have hEq : ∀ j : ℕ, angle n j = (j : ℝ) * a := by intro j; unfold angle a; ring
  simp_rw [hEq]
  apply le_of_mul_le_mul_left _ (show 0 < 4 * sin a by positivity)
  rw [sum_sin_sq]
  change (2 * (r : ℝ) + 1) * sin a - sin ((2 * (r : ℝ) + 1) * a) ≤ _
  linarith only [hc, hs', hπ, pi_lt_d4]

/-- The permitted upper coefficients of the short prefix at even orders. -/
def PriceCap (n : ℕ) (c : ℕ → ℝ) : Prop :=
  ∀ j ∈ Icc 1 (n / 4), c j ≤ 1.5 ∧ (n < 256 → 4 ∣ n → c j ≤ 1.43)

theorem short_mass (hn : 128 ≤ n) (he : Even n) (hc : PriceCap n c) :
    2 * (∑ j ∈ layers n, shortWeight n (n / 4) c j) ≤ 0.64 * n := by
  let r := n / 4
  have hsum : (∑ j ∈ layers n, shortWeight n r c j) =
      ∑ j ∈ Icc 1 r, (1 + c j * sin (angle n j) ^ 2) := by
    simp only [shortWeight, ← sum_filter]
    have h : (layers n).filter (fun j => j ≤ r) = Icc 1 r := by
      ext j
      simp only [mem_filter, mem_layers, mem_Icc]
      unfold r
      omega
    rw [h]
  have hb (C : ℝ) (hC : 0 ≤ C) (h : ∀ j ∈ Icc 1 r, c j ≤ C) :
      (∑ j ∈ layers n, shortWeight n r c j) ≤
        r + C * ((r : ℝ) / 2 + 1 / 4 - 0.0795 * n) := by
    rw [hsum, sum_add_distrib, sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul, mul_one]
    refine add_le_add le_rfl (le_trans ?_ (mul_le_mul_of_nonneg_left (sin_quarter hn he) hC))
    rw [Finset.mul_sum]
    exact sum_le_sum fun j hj => mul_le_mul_of_nonneg_right (h j hj) (sq_nonneg _)
  have hr : 4 * (r : ℝ) ≤ n := by exact_mod_cast (show 4 * r ≤ n by unfold r; omega)
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have h₁ := hb 1.5 (by norm_num) (fun j hj => (hc j hj).1)
  change 2 * (∑ j ∈ layers n, shortWeight n r c j) ≤ _
  by_cases h : 256 ≤ n
  · have h' : 256 ≤ (n : ℝ) := by exact_mod_cast h
    linarith only [h', h₁, hr]
  by_cases h₄ : 4 ∣ n
  · have h₂ := hb 1.43 (by norm_num) (fun j hj => (hc j hj).2 (by omega) h₄)
    linarith only [hn', h₂, hr]
  · have hr' : 4 * (r : ℝ) + 1 ≤ n := by
      exact_mod_cast (show 4 * r + 1 ≤ n by unfold r; omega)
    linarith only [hn', h₁, hr']

end Erdos1045.Cone
