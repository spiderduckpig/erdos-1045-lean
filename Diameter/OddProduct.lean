module

public import Diameter.Defs
public import Diameter.Base
public import Diameter.OddLayers
public import Diameter.Perimeter
public import Diameter.Regular

/-!
# Chord entropy and the ordered product

All sums use both orientations in the definition of Δ.  The chord-layer
sum is over positive offsets at most n/2, with half weight at n/2 when
that offset is an integer.  This convention works for both parities.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter
open scoped Real Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ}

/-- Chord of the comparison polygon. -/
theorem norm_scaled_regular_gap (hR : 0 < R) {k : ℕ} (hk : k < n) (i : Fin n) :
    ‖(R : ℂ) * regular n (i + (k : Fin n)) - (R : ℂ) * regular n i‖ =
      2 * R * Real.sin (angle n k) := by
  rw [← mul_sub, norm_mul, Complex.norm_of_nonneg hR.le, norm_regular_sub,
    add_sub_cancel_left, Fin.val_cast_of_lt hk, angle]
  ring

/-- Exact logarithmic identity for comparison with a polygon of arbitrary
positive circumradius. -/
theorem log_Δ_eq_layers (hz : Function.Injective z) (hR : 0 < R) :
    Real.log (Δ z) - Real.log (R ^ (n * (n - 1)) * (n : ℝ) ^ n) =
      2 * ∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i) := by
  have hw : Function.Injective (fun i => (R : ℂ) * regular n i) := by
    intro i j hij
    exact regular_injective n (mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr hR.ne') hij)
  have h := log_Δ_sub_eq_layers hz hw
  rw [Δ_scaled_regular, Complex.norm_of_nonneg hR.le] at h
  rw [h]
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have hkn : k < n := by
    have := mem_Icc.mp hk
    omega
  unfold weight X
  simp_rw [norm_scaled_regular_gap hR hkn]

theorem log_Δ_eq_Y_sub_V (hz : Function.Injective z) (hR : 0 < R) :
    Real.log (Δ z) - Real.log (R ^ (n * (n - 1)) * (n : ℝ) ^ n) =
      2 * ∑ k ∈ Icc 1 (n / 2), weight n k * (Y z R k - V z R k) := by
  rw [log_Δ_eq_layers hz hR]
  simp_rw [log_sum_eq]

/-- The logarithmic comparison is exactly equivalent to the perimeter
bound when R is the comparison radius. -/
theorem Δ_le_iff (hz : Function.Injective z) (hR : 0 < R) :
    Δ z ≤ R ^ (n * (n - 1)) * (n : ℝ) ^ n ↔
      (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) ≤ 0 := by
  have hn := NeZero.pos n
  rw [← Real.log_le_log_iff (Δ_pos_iff.mpr hz) (by positivity),
    ← sub_nonpos, log_Δ_eq_layers hz hR]
  constructor <;> intro h <;> linarith only [h]

theorem total_V_nonneg (hz : Function.Injective z) (hR : 0 < R) :
    0 ≤ ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k := by
  refine sum_nonneg fun k hk => ?_
  exact mul_nonneg (weight_pos _ _).le (V_nonneg hz hR (mem_Icc.mp hk).1 (mem_Icc.mp hk).2)

theorem Δ_le_of_entropy (hz : Function.Injective z) (hR : 0 < R)
    {ε : ℝ} (hε : 0 ≤ ε)
    (he : (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) ≤
      -ε * ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k) :
    Δ z ≤ R ^ (n * (n - 1)) * (n : ℝ) ^ n :=
  (Δ_le_iff hz hR).mpr (he.trans
    (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hε) (total_V_nonneg hz hR)))

/-- Radius of the regular polygon of the same perimeter. -/
def sideRadius (z : Fin n → ℂ) : ℝ :=
  (∑ i, ‖z (i + 1) - z i‖) / (2 * n * Real.sin (π / n))

theorem sin_pi_div_pos (hn : 2 ≤ n) : 0 < Real.sin (π / n) := by
  simpa only [angle, Nat.cast_one, mul_one] using
    (sin_angle_pos (n := n) (k := 1) (by decide) (by omega))

theorem sideRadius_pos (hn : 2 ≤ n) (hz : Function.Injective z) : 0 < sideRadius z := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs := sin_pi_div_pos hn
  have hone : (1 : Fin n) ≠ 0 := by
    rw [Fin.one_eq_mk_of_lt (by omega)]
    intro h
    have h' := congrArg Fin.val h
    simp at h'
  apply div_pos _ (by positivity)
  refine sum_pos (fun i _ => norm_pos_iff.mpr (sub_ne_zero.mpr (hz.ne ?_))) univ_nonempty
  exact fun h => hone (add_left_cancel (h.trans (add_zero i).symm))

theorem Y_one_eq (z : Fin n → ℂ) (R : ℝ) :
    Y z R 1 = (∑ i, ‖z (i + 1) - z i‖) / (2 * R * Real.sin (π / n)) - n := by
  simp only [Y, X, angle, Nat.cast_one, mul_one, sum_sub_distrib, sum_const, card_univ,
    Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, ← sum_mul]

theorem Y_one_zero_iff (hn : 2 ≤ n) (hR : 0 < R) :
    Y z R 1 = 0 ↔ sideRadius z = R := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have hs := sin_pi_div_pos hn
  rw [Y_one_eq, sub_eq_zero, div_eq_iff (by positivity), sideRadius,
    div_eq_iff (by positivity)]
  rw [show (n : ℝ) * (2 * R * Real.sin (π / n)) =
    R * (2 * n * Real.sin (π / n)) by ring]

theorem Y_sideRadius (hn : 2 ≤ n) (hz : Function.Injective z) :
    Y z (sideRadius z) 1 = 0 :=
  (Y_one_zero_iff hn (sideRadius_pos hn hz)).mpr rfl

/-- At orders two and three only the edge layer occurs. -/
theorem first_layer_entropy (hn : 2 ≤ n) (hn' : n ≤ 3) (hY : Y z R 1 = 0) :
    (∑ k ∈ Icc 1 (n / 2), weight n k * ∑ i, Real.log (X z R k i)) =
      -(1 : ℝ) * ∑ k ∈ Icc 1 (n / 2), weight n k * V z R k := by
  rw [show n / 2 = 1 by omega, Icc_self, sum_singleton, sum_singleton, log_sum_eq, hY]
  ring

end Erdos1045.OddCase
