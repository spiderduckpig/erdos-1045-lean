module

public import Diameter.Defs
public import Diameter.OddBridgeSpectrum
public import Diameter.PerimeterBridge
public import Diameter.ConeEntropy

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter Spectral
open scoped Real Fin.NatCast

/-- Price of the quadratic term for one chord. -/
theorem deviation_le {x s c : ℝ} (hx : 0 < x) (hs : 0 ≤ s)
    (hc : 0 ≤ c) (hxs : x * s ≤ 1) :
    c * s ^ 2 * (x - 1) ^ 2 ≤ 2 * (c * s * (2 + s) / 3) * phi x := by
  have h₀ : 3 * (x - 1) ^ 2 ≤ 2 * (1 + 2 * x) * phi x := Cone.phi_lower hx
  have h₁ : 3 * s * (x - 1) ^ 2 ≤ 2 * (2 + s) * phi x := by
    linarith only [mul_le_mul_of_nonneg_left h₀ hs,
      mul_le_mul_of_nonneg_right hxs (phi_nonneg hx)]
  linarith only [mul_le_mul_of_nonneg_left h₁ (mul_nonneg hc hs)]

variable {n r j : ℕ} {c β p d : ℕ → ℝ} {x : ℝ}

/-- Scalar hypotheses on a short prefix. The retained fraction d of the
entropy can depend on the layer. -/
structure Prices (n r : ℕ) (c β p d : ℕ → ℝ) : Prop where
  short : r ≤ n / 4
  nonneg : ∀ j ∈ Icc 1 r, 0 ≤ c j
  transfer : Prefix n r (shortWeight n r c) β p
  cost : ∀ j ∈ Icc 1 r, prefixCost n r β p j + shortCharge n r c j ≤ 1 - d j
  retained : ∀ j ∈ layers n, d j ≤ 1

theorem Prices.chord (h : Prices n r c β p d) (hj : j ∈ layers n)
    (hx : 0 < x) (hs : 0 ≤ Real.sin (angle n j)) (hxs : x * Real.sin (angle n j) ≤ 1) :
    2 * (weight n j * (x - 1 - phi x) - shortWeight n r c j * (x - 1) +
      (prefixCost n r β p j + weight n j * d j) * phi x) ≤
        (weight n j - shortWeight n r c j) * (x ^ 2 - 1) := by
  have hp := phi_nonneg hx
  by_cases hr : j ≤ r
  · have hj' : j ∈ Icc 1 r := mem_Icc.mpr ⟨(mem_layers.mp hj).1, hr⟩
    have hw : weight n j = 1 := by
      have := h.short
      have := (mem_layers.mp hj).1
      exact ite_eq_right (by omega)
    have hc := h.cost j hj'
    rw [shortCharge, ite_eq_left hr] at hc
    rw [hw, shortWeight, ite_eq_left hr]
    linarith only [deviation_le hx hs (h.nonneg j hj') hxs, mul_le_mul_of_nonneg_right hc hp]
  · rw [shortWeight, ite_eq_right hr, prefixCost_zero n r β p (by omega : r ≤ j)]
    linarith only [mul_nonneg (weight_pos n j).le (sq_nonneg (x - 1)),
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (h.retained j hj) hp)
        (weight_pos n j).le]

variable [NeZero n] {z : Fin n → ℂ} {R : ℝ}

theorem X_mul_sin_le (hf : Feasible z) (hR : 1 ≤ R) (hj : j ∈ layers n) (i : Fin n) :
    X z R j i * Real.sin (angle n j) ≤ 1 := by
  have hs := sin_angle_pos (mem_layers.mp hj).1 (mem_layers.mp hj).2
  have hr := zero_lt_one.trans_le hR
  rw [X, div_mul_eq_mul_div, div_le_one (by positivity)]
  exact mul_le_mul_of_nonneg_right ((hf _ _).trans (by linarith)) hs.le

theorem Prices.layer (h : Prices n r c β p d) (hf : Feasible z)
    (hz : Function.Injective z) (hR : 1 ≤ R) (hj : j ∈ layers n) :
    2 * (weight n j * (Y z R j - V z R j) - shortWeight n r c j * Y z R j +
      (prefixCost n r β p j + weight n j * d j) * V z R j) ≤
        (weight n j - shortWeight n r c j) * (layerEnergy z R j - n) := by
  have hj' := mem_layers.mp hj
  have h' := sum_le_sum (s := univ) fun i _ ↦ h.chord hj
    (X_pos hz (zero_lt_one.trans_le hR) hj'.1 hj'.2 i)
    (sin_angle_pos hj'.1 hj'.2).le (X_mul_sin_le hf hR hj i)
  simpa only [← Finset.mul_sum, sum_add_distrib, sum_sub_distrib, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one, Y, V, layerEnergy] using h'

theorem Prices.logs (h : Prices n r c β p d) (ho : BoundaryOrder z)
    (hf : Feasible z) (hz : Function.Injective z) (hR : 1 ≤ R) :
    2 * (∑ j ∈ layers n, weight n j * ∑ i, Real.log (X z R j i)) ≤
      2 * (∑ j ∈ layers n, shortWeight n r c j) * Y z R 1 -
      2 * (∑ j ∈ layers n, weight n j * d j * V z R j) +
      ∑ j ∈ layers n, (weight n j - shortWeight n r c j) * (layerEnergy z R j - n) := by
  have hr : r ≤ n / 2 := by have := h.short; omega
  have ht := prefix_transfer_layers ho hz (zero_lt_one.trans_le hR) hr h.transfer
    (fun _ _ hj ↦ ite_eq_right (not_le.mpr hj))
  have hl := sum_le_sum (s := layers n) fun j hj ↦ h.layer hf hz hR hj
  simp only [add_mul, ← Finset.mul_sum, sum_add_distrib, sum_sub_distrib] at hl
  simp_rw [log_sum_eq]
  linarith only [hl, ht]

/-- The retained entropy and a spectral margin are both available in
the same comparison. Zero margin suffices for the non-strict inequality. -/
theorem Prices.bound (h : Prices n r c β p d) {G : ℝ}
    (hs : Spectrum n (shortWeight n r c) G) (hn : 2 ≤ n)
    (ho : BoundaryOrder z) (hf : Feasible z) (hz : Function.Injective z)
    (hR : 1 ≤ R) (hm : 2 ≤ 2 * R * Real.sin (angle n (n / 2))) :
    2 * (∑ j ∈ layers n, weight n j * ∑ i, Real.log (X z R j i)) ≤
      2 * (∑ j ∈ layers n, shortWeight n r c j) * Y z R 1 -
      2 * (∑ j ∈ layers n, weight n j * d j * V z R j) +
      -G * (n - (n : ℝ) / R ^ 2 *
        (‖hat (cyclic z) 1‖ ^ 2 + ‖hat (cyclic z) (-1)‖ ^ 2)) :=
  (h.logs ho hf hz hR).trans (add_le_add le_rfl (hs.energy hn hf hm))

end Erdos1045.OddCase
