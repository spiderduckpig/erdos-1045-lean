module

public import Diameter.Defs
public import Diameter.BoxMonotone

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Finset

theorem power_reflect {n : ℕ} [NeZero n] (f : Fin n → ℝ) {k : ℕ} (hk : k ≤ n) :
    power f (n - k) = power f k := by
  rw [power_eq_coeff, power_eq_coeff, coeff, coeff, Nat.cast_sub hk, ZMod.natCast_self,
    zero_sub, Spectral.hat_real_neg, RCLike.norm_conj]

def modePair (n k : ℕ) (i : Fin n) : ℝ :=
  (if i.val = k then 1 else 0) + (if i.val = n - k then 1 else 0)

theorem modePair_sum {n : ℕ} [NeZero n] (f : Fin n → ℝ) {k : ℕ} (hk : 0 < k)
    (hn : k < n) : ∑ i : Fin n, modePair n k i * power f i.val = 2 * power f k := by
  have h (l : ℕ) (hl : l < n) :
      ∑ i : Fin n, (if i.val = l then (1 : ℝ) else 0) * power f i.val = power f l := by
    have he : ∀ i : Fin n, i.val = l ↔ i = ⟨l, hl⟩ := fun i => by rw [Fin.ext_iff]
    simp [he, ite_mul]
  simp only [modePair, add_mul, sum_add_distrib]
  rw [h k hn, h (n - k) (by omega), power_reflect f hn.le, two_mul]

theorem gamma_reflect {m k : ℕ} (hk : Odd k) (hn : k ≤ 2 * m) :
    gamma (2 * m) (2 * m - k) = gamma (2 * m) k := by
  have h : Odd (2 * m - k) := by
    obtain ⟨a, ha⟩ := hk
    exact ⟨m - a - 1, by omega⟩
  let _ : NeZero (2 * m) := ⟨by obtain ⟨a, ha⟩ := hk; omega⟩
  rw [gamma_eq_g hk, gamma_eq_g h, Spectral.g_reflect hn]

theorem modePair_of_mem {n k : ℕ} {i : Fin n} (hk : 2 * k < n)
    (h : i.val = k ∨ i.val = n - k) : modePair n k i = 1 := by
  rcases h with h | h <;> simp [modePair, h, show k ≠ n - k by omega, show n - k ≠ k by omega]

theorem modePair_of_not {n k : ℕ} {i : Fin n} (h : ¬ (i.val = k ∨ i.val = n - k)) :
    modePair n k i = 0 := by
  simp [modePair, (not_or.mp h).1, (not_or.mp h).2]

theorem gamma_pair {m k : ℕ} {i : Fin (2 * m)} (hk : Odd k) (hn : k ≤ 2 * m)
    (h : i.val = k ∨ i.val = 2 * m - k) : gamma (2 * m) i.val = gamma (2 * m) k := by
  rcases h with h | h
  · rw [h]
  · rw [h, gamma_reflect hk hn]

theorem gamma_upper_price {m : ℕ} (hm : 9 ≤ m) {a b c d : ℝ}
    (ha : gamma (2 * m) 3 ≤ a) (hb : gamma (2 * m) 5 ≤ b)
    (hc : gamma (2 * m) 7 ≤ c) (hd : gamma (2 * m) 9 ≤ d) (i : Fin (2 * m)) :
    gamma (2 * m) i.val ≤ d + (a - d) * modePair (2 * m) 3 i +
      (b - d) * modePair (2 * m) 5 i + (c - d) * modePair (2 * m) 7 i -
      d * modePair (2 * m) 1 i := by
  by_cases h₁ : i.val = 1 ∨ i.val = 2 * m - 1
  · rw [gamma_pair (by decide : Odd 1) (by omega) h₁,
      modePair_of_mem (by omega) h₁, modePair_of_not (k := 3) (by omega),
      modePair_of_not (k := 5) (by omega), modePair_of_not (k := 7) (by omega)]
    simp [gamma, active]
  rw [modePair_of_not h₁]
  by_cases h₃ : i.val = 3 ∨ i.val = 2 * m - 3
  · rw [gamma_pair (by decide : Odd 3) (by omega) h₃,
      modePair_of_mem (by omega) h₃, modePair_of_not (k := 5) (by omega),
      modePair_of_not (k := 7) (by omega)]
    linarith
  rw [modePair_of_not h₃]
  by_cases h₅ : i.val = 5 ∨ i.val = 2 * m - 5
  · rw [gamma_pair (by decide : Odd 5) (by omega) h₅,
      modePair_of_mem (by omega) h₅, modePair_of_not (k := 7) (by omega)]
    linarith
  rw [modePair_of_not h₅]
  by_cases h₇ : i.val = 7 ∨ i.val = 2 * m - 7
  · rw [gamma_pair (by decide : Odd 7) (by omega) h₇, modePair_of_mem (by omega) h₇]
    linarith
  rw [modePair_of_not h₇]
  simp only [mul_zero, add_zero, sub_zero]
  by_cases h : active (2 * m) i.val
  · obtain ⟨⟨k, he⟩, hl, hu⟩ := h
    exact (gamma_middle (by decide : 2 ≤ 9) (by decide) (by omega) (by omega)).trans hd
  · rw [gamma, ite_eq_right h]
    exact (gamma_nonneg _ _).trans hd

theorem V_upper_price {m : ℕ} (hm : 9 ≤ m) {f : Fin (2 * m) → ℝ} {A a b c d : ℝ}
    (hf : IsSign A f)
    (ha : gamma (2 * m) 3 ≤ a) (hb : gamma (2 * m) 5 ≤ b)
    (hc : gamma (2 * m) 7 ≤ c) (hd : gamma (2 * m) 9 ≤ d) :
    V f ≤ d * A ^ 2 / 2 + (a - d) * power f 3 + (b - d) * power f 5 +
      (c - d) * power f 7 - d * power f 1 := by
  let _ : NeZero (2 * m) := ⟨by omega⟩
  have h₀ : 2 * V f = ∑ i : Fin (2 * m), gamma (2 * m) i.val * power f i.val := by
    rw [V_eq_sum, mul_sum]
    refine sum_congr rfl fun i _ => ?_
    ring
  have h₁ : 2 * V f ≤ ∑ i : Fin (2 * m),
      (d * power f i.val + (a - d) * (modePair (2 * m) 3 i * power f i.val) +
      (b - d) * (modePair (2 * m) 5 i * power f i.val) +
      (c - d) * (modePair (2 * m) 7 i * power f i.val) -
      d * (modePair (2 * m) 1 i * power f i.val)) := by
    rw [h₀]
    refine sum_le_sum fun i _ => ?_
    exact (mul_le_mul_of_nonneg_right (gamma_upper_price hm ha hb hc hd i)
      (power_nonneg f i.val)).trans_eq (by ring)
  simp only [sum_sub_distrib, sum_add_distrib, ← mul_sum] at h₁
  rw [power_sum_sign hf, modePair_sum f (by decide : 0 < 3) (by omega),
    modePair_sum f (by decide : 0 < 5) (by omega), modePair_sum f (by decide : 0 < 7) (by omega),
    modePair_sum f (by decide : 0 < 1) (by omega)] at h₁
  linarith

theorem V_coarse {m : ℕ} (hm : 9 ≤ m) {f : Fin (2 * m) → ℝ} {A : ℝ} (hf : IsSign A f) :
    V f ≤ gamma (2 * m) 5 * A ^ 2 / 2 +
      (gamma (2 * m) 3 - gamma (2 * m) 5) * power f 3 - gamma (2 * m) 5 * power f 1 := by
  have h₇ := gamma_middle (m := m) (j := 7) (by decide : 2 ≤ 5) (by decide)
    (by decide) (by omega)
  have h₉ := gamma_middle (m := m) (j := 9) (by decide : 2 ≤ 5) (by decide)
    (by decide) (by omega)
  simpa using V_upper_price hm hf le_rfl le_rfl h₇ h₉

theorem score_coarse {m : ℕ} (hm : 9 ≤ m) (s : Fin (2 * m) → Bool) :
    score s ≤ gamma (2 * m) 5 * amplitude (2 * m) ^ 2 / 2 +
      (gamma (2 * m) 3 - gamma (2 * m) 5) * power (field s) 3 := by
  exact (V_coarse hm (field_sign s)).trans
    (sub_le_self _ (mul_nonneg (gamma_nonneg _ _) (power_nonneg _ _)))

end Erdos1045.Box
