module

public import Diameter.Defs
public import Diameter.FrozenHarmonic
public import Diameter.TailFree
import Diameter.BuildAfterFourierMultiplier

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Finset
open Erdos1045.Spectral (w w_mul_nat norm_w hat hat_zero hat_translate energy energy_eq_sum inversion)

variable {n m : ℕ} [NeZero n] [NeZero m]

def weight (k : ZMod n) := (k.val : ℝ) * ((n : ℝ) - k.val)

theorem weight_pos {k : ZMod n} (hk : k ≠ 0) : 0 < weight k := by
  have h₁ : 0 < (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)
  have h₂ : (k.val : ℝ) < n := by exact_mod_cast k.val_lt
  exact mul_pos h₁ (sub_pos.mpr h₂)

theorem weight₀ (k : ZMod n) : 0 ≤ weight k := by
  by_cases hk : k = 0
  · simp [weight, hk]
  exact (weight_pos hk).le

theorem reciprocal (k : ZMod n) :
    (weight k)⁻¹ = (1 / (k.val : ℝ) + 1 / ((-k).val : ℝ)) * (n : ℝ)⁻¹ := by
  by_cases hk : k = 0
  · simp [weight, hk]
  have : NeZero k := ⟨hk⟩
  have h₁ : 0 < (k.val : ℝ) := by exact_mod_cast Nat.pos_of_ne_zero ((ZMod.val_ne_zero k).mpr hk)
  have h₂ : (k.val : ℝ) < n := by exact_mod_cast k.val_lt
  have h₃ := sub_pos.mpr h₂
  have hn := h₁.trans h₂
  rw [weight, ZMod.val_neg_of_ne_zero, Nat.cast_sub k.val_lt.le]
  field_simp
  ring

theorem reciprocal_sum (m : ℕ) [NeZero m] :
    ∑ k : ZMod m, (weight k)⁻¹ = 2 * Secant.harmonic m / m := by
  have h : (∑ k : ZMod m, 1 / ((-k).val : ℝ)) = Secant.harmonic m :=
    Equiv.sum_comp (Equiv.neg (ZMod m)) (fun k => 1 / (k.val : ℝ))
  simp_rw [reciprocal, ← sum_mul, sum_add_distrib, h]
  unfold Secant.harmonic
  ring

def doubleIndex (i : ZMod m) := ((2 * i.val : ℕ) : ZMod (2 * m))

theorem double_val (i : ZMod m) : (doubleIndex i).val = 2 * i.val := by
  rw [doubleIndex, ZMod.val_natCast, Nat.mod_eq_of_lt (Nat.mul_lt_mul_of_pos_left i.val_lt (by decide))]

theorem even_reciprocal (m : ℕ) [NeZero m] :
    ∑ k : ZMod (2 * m), (if Even k.val then (weight k)⁻¹ else 0) =
      Secant.harmonic m / ((2 * m : ℕ) : ℝ) := by
  have he : (∑ i : ZMod m, (weight (doubleIndex i))⁻¹) =
      ∑ k : ZMod (2 * m) with Even k.val, (weight k)⁻¹ := by
    refine sum_bij (fun i _ => doubleIndex i) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro i _
      rw [mem_filter, double_val]
      exact ⟨mem_univ _, even_two_mul _⟩
    · intro i _ j _ h
      have hh := congrArg ZMod.val h
      rw [double_val, double_val] at hh
      exact ZMod.val_injective _ (by omega)
    · intro k hk
      obtain ⟨b, hb⟩ := (mem_filter.mp hk).2
      have hb' : b < m := by have := k.val_lt; omega
      refine ⟨(b : ZMod m), mem_univ _, ?_⟩
      apply ZMod.val_injective
      rw [double_val, ZMod.val_natCast, Nat.mod_eq_of_lt hb']
      omega
  have hx (i : ZMod m) : weight (doubleIndex i) = 4 * weight i := by
    rw [weight, weight, double_val]
    push_cast
    ring
  rw [← sum_filter, ← he]
  simp only [hx, mul_inv, ← mul_sum, reciprocal_sum, Nat.cast_mul, Nat.cast_ofNat]
  ring

variable {z : ZMod (2 * m) → ℂ}

theorem odd_zero (hp : ∀ i, z (i + m) = z i) (k : ZMod (2 * m)) (hk : ¬Even k.val) :
    hat z k = 0 := by
  have h₁ := hat_translate z m k
  have h₂ : w ((m : ZMod (2 * m)) * k) = -1 := by
    have h₃ := w_mul_nat (m : ZMod (2 * m)) k.val
    rw [ZMod.natCast_zmod_val, Tail.w_half rfl, (Nat.not_even_iff_odd.mp hk).neg_one_pow] at h₃
    exact h₃
  rw [show (fun i => z (i + m)) = z from funext hp, h₂, neg_one_mul] at h₁
  exact neg_eq_self.mp h₁.symm

theorem even_gap {k : ZMod (2 * m)} (he : Even k.val) (hk : k ≠ 0) :
    2 * (((2 * m : ℕ) : ℝ) - 2) ≤ weight k := by
  have hpos := (ZMod.val_ne_zero k).mpr hk
  have hlt := k.val_lt
  obtain ⟨b, hb⟩ := he
  have hl : (2 : ℝ) ≤ k.val := by exact_mod_cast (show 2 ≤ k.val by omega)
  have hu : (k.val : ℝ) + 2 ≤ ((2 * m : ℕ) : ℝ) := by
    exact_mod_cast (show k.val + 2 ≤ 2 * m by omega)
  unfold weight
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

end Erdos1045.Frozen
