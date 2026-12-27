module

public import Diameter.Defs
public import Diameter.OddBridgeDefs
public import Diameter.FourierEdge

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter Spectral
open scoped Real Fin.CommRing

variable {n j : ℕ} [NeZero n] {z : Fin n → ℂ} {R : ℝ}

/-- Index the list of sites by the cyclic group. -/
def cyclic (z : Fin n → ℂ) (i : ZMod n) : ℂ :=
  z ((ZMod.finEquiv n).symm i)

/-- The sum of the squared normalized chord lengths in one layer. -/
def layerEnergy (z : Fin n → ℂ) (R : ℝ) (j : ℕ) : ℝ :=
  ∑ i, X z R j i ^ 2

theorem norm_w_sub_one_sq (j : ℕ) (l : ZMod n) :
    ‖w ((j : ZMod n) * l) - 1‖ ^ 2 = 4 * Real.sin (angle n (j * l.val)) ^ 2 := by
  have he : (j : ZMod n) * l = ((j * l.val : ℕ) : ZMod n) := by
    rw [Nat.cast_mul, ZMod.natCast_zmod_val]
  rw [he, w_natCast_sub_one, norm_mul, norm_phase, mul_one, norm_mul, Complex.norm_I,
    mul_one, norm_mul, Complex.norm_ofNat, Complex.norm_real, Real.norm_eq_abs,
    mul_pow, sq_abs]
  unfold sine angle
  ring

theorem diff_parseval (f : ZMod n → ℂ) (j : ℕ) :
    (∑ i, ‖f (i + (j : ZMod n)) - f i‖ ^ 2) =
      n * ∑ l : ZMod n, 4 * Real.sin (angle n (j * l.val)) ^ 2 * ‖hat f l‖ ^ 2 := by
  rw [parseval (fun i ↦ f (i + (j : ZMod n)) - f i)]
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  rw [hat_sub, hat_translate, ← sub_one_mul, norm_mul, mul_pow, norm_w_sub_one_sq]

theorem layerEnergy_eq (z : Fin n → ℂ) (R : ℝ) (j : ℕ) :
    layerEnergy z R j = (n : ℝ) / R ^ 2 *
      ∑ l : ZMod n, Q n j l.val * ‖hat (cyclic z) l‖ ^ 2 := by
  have h : (∑ i, ‖z (i + (j : Fin n)) - z i‖ ^ 2) =
      ∑ i, ‖cyclic z (i + (j : ZMod n)) - cyclic z i‖ ^ 2 := by
    rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
    refine sum_congr rfl fun i _ ↦ ?_
    change _ = ‖cyclic z (ZMod.finEquiv n i + (j : ZMod n)) -
      cyclic z (ZMod.finEquiv n i)‖ ^ 2
    have hc : (ZMod.finEquiv n).symm (j : ZMod n) = (j : Fin n) :=
      map_natCast (ZMod.finEquiv n).symm j
    simp [cyclic, hc]
  unfold layerEnergy X
  simp_rw [div_pow]
  rw [← sum_div, h, diff_parseval, Finset.mul_sum, Finset.sum_div, Finset.mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  simp only [Q, mul_pow, div_eq_mul_inv, mul_inv_rev]
  ring

theorem residual_energy (z : Fin n → ℂ) (R : ℝ) (ω : ℕ → ℝ) :
    (∑ j ∈ layers n, (weight n j - ω j) * layerEnergy z R j) =
      (n : ℝ) / R ^ 2 * ∑ l : ZMod n, H n ω l.val * ‖hat (cyclic z) l‖ ^ 2 := by
  simp_rw [layerEnergy_eq, H, Finset.sum_mul, Finset.mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun l _ ↦ sum_congr rfl fun j _ ↦ by ring

theorem layerEnergy_last_le (hf : Feasible z) (hR : 2 ≤ 2 * R * Real.sin (angle n (n / 2))) :
    layerEnergy z R (n / 2) ≤ n := by
  have hd : 0 < 2 * R * Real.sin (angle n (n / 2)) := zero_lt_two.trans_le hR
  calc
    layerEnergy z R (n / 2) ≤ ∑ _ : Fin n, (1 : ℝ) := by
      refine sum_le_sum fun i _ ↦ ?_
      have h : X z R (n / 2) i ≤ 1 := (div_le_one hd).mpr ((hf _ _).trans hR)
      exact pow_le_one₀ (div_nonneg (norm_nonneg _) hd.le) h
    _ = n := by simp

end Erdos1045.OddCase
