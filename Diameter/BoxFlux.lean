module

public import Diameter.Defs
public import Diameter.BoxSelection

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Finset

def flux (w x : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ range k, w i * (x (i + 1) - x i)

theorem flux_succ (w x : ℕ → ℝ) (k : ℕ) :
    flux w x (k + 1) = flux w x k + w k * (x (k + 1) - x k) :=
  sum_range_succ _ _

theorem flux_const {a b : ℕ} {c : ℝ} {x : ℕ → ℝ} (w : ℕ → ℝ)
    (hab : a ≤ b) (hx : ∀ i, a ≤ i → i ≤ b → x i = c) :
    flux w x b = flux w x a := by
  induction b, hab using Nat.le_induction with
  | base => rfl
  | succ b hb ih =>
    rw [flux_succ, hx _ (by omega) le_rfl, hx _ hb (by omega), sub_self, mul_zero,
      add_zero, ih (fun i hi hi' => hx i hi (by omega))]

/-- Summation by parts across a transition with arbitrary oscillation
between the endpoints. -/
theorem flux_mono {a b : ℕ} {w x : ℕ → ℝ}
    (hab : a < b) (hw : ∀ i, a ≤ i → i + 1 < b → w i ≤ w (i + 1))
    (hx : ∀ i, -1 ≤ x i) :
    flux w x b - flux w x a ≤ w (b - 1) * (x b + 1) - w a * (x a + 1) := by
  induction b, hab using Nat.le_induction with
  | base =>
    rw [flux_succ, Nat.succ_sub_one, Nat.succ_eq_add_one]
    exact le_of_eq (by ring)
  | succ b hb ih =>
    have h₀ := ih (fun i hi hi' => hw i hi (by omega))
    have h₁ : w (b - 1) ≤ w b := by
      simpa only [show b - 1 + 1 = b by omega] using hw (b - 1) (by omega) (by omega)
    have h₂ := mul_le_mul_of_nonneg_right h₁ (show 0 ≤ x b + 1 by linarith [hx b])
    rw [flux_succ, Nat.add_sub_cancel]
    linarith

/-- Two neighboring ascending transitions, one represented using a half-turn.
The middle positive block has endpoints u+1 and v in zero-based slot coordinates. -/
theorem flux_drop {m u v a b c d : ℕ} {w x : ℕ → ℝ}
    (huv : u < v) (hva : v + 2 ≤ a) (hab : a < b) (hbc : b ≤ c)
    (hcd : c < d) (hdm : d ≤ m)
    (hx : ∀ i, -1 ≤ x i) (hx₀ : x 0 = 1) (hxu : x (u + 1) = -1)
    (hx₁ : ∀ i, u + 2 ≤ i → i ≤ v + 1 → x i = 1)
    (hx₂ : ∀ i, v + 2 ≤ i → i ≤ a → x i = -1)
    (hx₃ : ∀ i, b ≤ i → i ≤ c → x i = 1)
    (hx₄ : ∀ i, d ≤ i → i ≤ m → x i = -1)
    (hw₀ : 0 ≤ w 0) (hw₁ : w (b - 1) ≤ -0.083) (hw₂ : 0.083 ≤ w c)
    (hm₀ : ∀ i, 0 ≤ i → i + 1 < u + 1 → w i ≤ w (i + 1))
    (hm₁ : ∀ i, a ≤ i → i + 1 < b → w i ≤ w (i + 1))
    (hm₂ : ∀ i, c ≤ i → i + 1 < d → w i ≤ w (i + 1)) :
    flux w x m ≤ -0.332 + 2 * w (u + 1) - 2 * w (v + 1) := by
  have e₀ := flux_mono (by omega : 0 < u + 1) hm₀ hx
  have e₁ := flux_mono hab hm₁ hx
  have e₂ := flux_mono hcd hm₂ hx
  rw [hx₀, hxu, show flux w x 0 = 0 by simp [flux]] at e₀
  rw [hx₂ _ hva le_rfl, hx₃ _ le_rfl hbc] at e₁
  rw [hx₃ _ hbc le_rfl, hx₄ _ le_rfl hdm] at e₂
  have p₁ := flux_succ w x (u + 1)
  have p₂ := flux_succ w x (v + 1)
  rw [hxu, hx₁ _ le_rfl (by omega)] at p₁
  rw [hx₁ _ (by omega) le_rfl, hx₂ _ le_rfl hva] at p₂
  linarith only [e₀, e₁, e₂, p₁, p₂, hw₀, hw₁, hw₂,
    flux_const w (show u + 2 ≤ v + 1 by omega) hx₁,
    flux_const w hva hx₂, flux_const w hbc hx₃, flux_const w hdm hx₄]

def convolution (m : ℕ) (x : ℕ → ℝ) (j : ℕ) : ℝ :=
  ∑ k ∈ range m, kernel (2 * m) ((j : ℤ) - k) * x (k + 1)

def weights (m j k : ℕ) : ℝ := kernel (2 * m) ((j : ℤ) + 1 - k)

theorem convolution_diff {m : ℕ} [NeZero m] {x : ℕ → ℝ} (hx : x m = -x 0) (j : ℕ) :
    convolution m x (j + 1) - convolution m x j = flux (weights m j) x m := by
  let F : ℕ → ℝ := fun k => weights m j k * x k
  have h := sum_range_succ' F m
  rw [sum_range_succ] at h
  have h₁ : ∑ k ∈ range m, F (k + 1) = convolution m x j := by
    unfold convolution
    refine sum_congr rfl fun k _ => ?_
    dsimp only [F, weights]
    rw [show (j : ℤ) + 1 - ↑(k + 1) = (j : ℤ) - k by omega]
  have h₂ : F m = F 0 := by
    simp [F, weights, hx, kernel_sub_half]
  rw [h₁, h₂] at h
  have he : ∑ k ∈ range m, F k = convolution m x j := add_right_cancel h
  rw [flux]
  simp only [mul_sub, sum_sub_distrib]
  rw [show ∑ k ∈ range m, weights m j k * x k = _ from he]
  simp [weights, convolution]

theorem pulse_sum (m u v : ℕ) (huv : u ≤ v) :
    ∑ k ∈ range (v - u),
      (weights m (u + k) (u + 1) - weights m (u + k) (v + 1)) =
      kernel (2 * m) 0 - kernel (2 * m) (↑(v - u) : ℤ) := by
  let F : ℕ → ℝ := fun k => kernel (2 * m) k
  have h₁ : ∑ k ∈ range (v - u), weights m (u + k) (u + 1) = ∑ k ∈ range (v - u), F k := by
    refine sum_congr rfl fun k _ => ?_
    unfold weights
    rw [show (↑(u + k) : ℤ) + 1 - ↑(u + 1) = (k : ℤ) by omega]
  have h₂ : ∑ k ∈ range (v - u), weights m (u + k) (v + 1) =
      ∑ k ∈ range (v - u), F (k + 1) := by
    rw [← sum_range_reflect (fun k => F (k + 1)) (v - u)]
    refine sum_congr rfl fun k hk => ?_
    have hk' := mem_range.mp hk
    unfold weights
    rw [show (↑(u + k) : ℤ) + 1 - ↑(v + 1) = -(↑(v - u - 1 - k + 1) : ℤ) by omega,
      kernel_neg]
  rw [sum_sub_distrib, h₁, h₂]
  have h := sum_range_succ' F (v - u)
  rw [sum_range_succ] at h
  have h₀ : F 0 = kernel (2 * m) 0 := by simp [F]
  have hd : F (v - u) = kernel (2 * m) (↑(v - u) : ℤ) := rfl
  linarith

theorem block_drop {m u v : ℕ} [NeZero m] {x : ℕ → ℝ} (huv : u < v) (hx : x m = -x 0)
    (hd : ∀ j, u ≤ j → j < v → flux (weights m j) x m ≤
      -0.332 + 2 * weights m j (u + 1) - 2 * weights m j (v + 1)) :
    convolution m x v - convolution m x u ≤ -0.332 +
      2 * (kernel (2 * m) 0 - kernel (2 * m) (↑(v - u) : ℤ)) := by
  have h : (∑ k ∈ range (v - u),
      (convolution m x (u + (k + 1)) - convolution m x (u + k))) ≤
      ∑ k ∈ range (v - u), (-0.332 +
        2 * (weights m (u + k) (u + 1) - weights m (u + k) (v + 1))) := by
    refine sum_le_sum fun k hk => ?_
    have hk' := mem_range.mp hk
    rw [← add_assoc, convolution_diff hx]
    linarith [hd (u + k) (by omega) (by omega)]
  rw [sum_range_sub (fun k => convolution m x (u + k)), show u + (v - u) = v by omega,
    add_zero, sum_add_distrib, sum_const, card_range, nsmul_eq_mul,
    ← mul_sum, pulse_sum m u v huv.le] at h
  have h' : (1 : ℝ) ≤ ((v - u : ℕ) : ℝ) := by exact_mod_cast (show 1 ≤ v - u by omega)
  linarith

end Erdos1045.Box
