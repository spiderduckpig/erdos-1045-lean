module

public import Diameter.FourierFilterLog
public import Diameter.FiltersPriced
public import Diameter.FiltersRates
public import Diameter.FiltersEven
import Diameter.BuildGroup0367

/-!
# Rescaled sector bound on a band of reference amplitudes
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Filters

open Finset Tail Spectral

private theorem radial_square {n : ℕ} [NeZero n] (U : ZMod n → ℂ) :
    mean (fun i ↦ (radial U i)^2) = (n:ℝ)⁻¹ * ∑ i, (edgeImag U i)^2 := by
  rw [mean, ← sum_grid (fun i ↦ (radial U i)^2)]
  congr 1
  refine sum_congr rfl fun i _ ↦ ?_
  change (grid (radial U) i)^2 = _
  rw [grid_radial, neg_sq]

private theorem scaled_cost {n F x c S W ξ t : ℝ} (hn : 0 < n)
    (hx : 0 ≤ x) (hx' : x < 1) (hc : 2*F ≤ c*(1-x^2))
    (hs : 0 ≤ S) (ht : 0 ≤ t) (hw : 0 ≤ W) (hr : 0 ≤ ξ) :
    n^2 * ((F/n)^2/2 + 2/(1-x^2) *
      (F/n*((1+t)*S)+x*(F/n*(1.253*W+0.708*ξ)))) ≤
    F^2/2 + c*((1+t)*(n*S) + x*(1.253*(n*W)+0.708*(n*ξ))) := by
  have hd : 0 < 1 - x^2 := by nlinarith
  have hc' : 2*F/(1-x^2) ≤ c := (div_le_iff₀ hd).mpr hc
  refine le_trans (b := F^2/2 + 2*F/(1-x^2) *
    ((1+t)*(n*S) + x*(1.253*(n*W)+0.708*(n*ξ)))) ?_ ?_
  · exact le_of_eq (by field_simp)
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hc' (by positivity))

theorem priced_log_fourth {n m : ℕ} [NeZero n] (hn : 34 ≤ n) (hm : n = 2*m)
    {q : Band ℝ} {G H τ δ b R S W ξ : ℝ}
    (hq : q.Priced n G τ δ b R) (rates : Rates n G H)
    {f : Fin n → ℝ} (ha : Tail.AntiField f m)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    {θ : ZMod n → ℝ} (hp : ∀ i, θ (i+m) = θ i)
    {z : ZMod n → ℂ} (hz : ∀ i, z i = Spectral.w i + Spectral.angleField θ i +
      (Tail.complete n f i + U i))
    (hf : ∀ p : Tail.Pair n, ‖Tail.ratios (Tail.complete n f) p‖ ≤ q.x)
    (hc : ∀ p : Tail.Pair n, Tail.ratios z p ≠ 0 ∧
      ‖Tail.ratios z p‖ ≤ R ∧ |(Tail.ratios z p).arg| ≤ b)
    (hfourth : (n:ℝ)^2 * Frozen.fourth (Tail.ratios (Tail.complete n f)) ≤ q.F^2)
    (hangle : Angular θ τ q.t S)
    (hr : 0 ≤ ξ) (hr' : ξ^2 = Tail.mean (fun i ↦ (Tail.radial U i)^2))
    (hw : 0 ≤ W) (hw' : W^2 = Spectral.V (Tail.edgeReal U))
    (hcenter : Spectral.energy U ≤ (1.253*W+0.708*ξ)^2) :
    (n:ℝ)^2*((∑ p : Tail.Pair n, 2 * Real.log ‖Tail.ratios z p‖) - Box.V f) ≤
      (n:ℝ)^2 * Tail.mean (fun i ↦ Box.T f i * Tail.radial U i) +
      q.F^2/2 + q.twice*((1+q.t)*(n*S) + q.x*(1.253*(n*W)+0.708*(n*ξ))) -
      q.A*(n*S)^2 - q.B*(n*W)^2 + q.C*(n*ξ)^2 := by
  have hn₆ : 6 ≤ n := by omega
  have hn₀ : (0:ℝ) < n := by positivity
  have hF : Frozen.fourth (ratios (complete n f)) ≤ (q.F / n)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity), mul_comm]
    exact hfourth
  have hG : ∀ j, Odd j → 3 ≤ j → j + 3 ≤ n → g n j ≤ G := by
    intro j hj h₁ h₂
    rw [← gamma_active (show Box.active n j from ⟨hj,h₁,h₂⟩)]
    exact rates.coeff j (by omega)
  have ho := center_penalty hn₆ hm hu hq.odd hG
  rw [radial_square] at hr'
  rw [hq.lower, hq.upper, ← hr', ← hw'] at ho
  have he := hangle.penalty hq.l₀ hq.ordered hq.correction hq.corr hq.angular
  have hS := hangle.norm
  have hT := hq.t₀
  have hF₀ := hq.F₀
  have hl := filter_log_fourth hn₆ hm ha hu hp hz hq.disk hf hc (by positivity)
    (by positivity) (by positivity) hF hangle.size hcenter
  have hh := scaled_cost hn₀ hq.disk.positive hq.disk.small hq.co hS hT hw hr
  have hn₂ := sq_nonneg (n:ℝ)
  linarith only [mul_le_mul_of_nonneg_left hl hn₂, mul_le_mul_of_nonneg_left ho hn₂,
    mul_le_mul_of_nonneg_left he hn₂, hh]

theorem priced_log {n m : ℕ} [NeZero n] (hn : 34 ≤ n) (hm : n = 2*m)
    {q : Band ℝ} {G H τ δ b R S W ξ : ℝ}
    (hq : q.Priced n G τ δ b R) (rates : Rates n G H)
    {f : Fin n → ℝ} (ha : Tail.AntiField f m)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    {θ : ZMod n → ℝ} (hp : ∀ i, θ (i+m) = θ i)
    {z : ZMod n → ℂ} (hz : ∀ i, z i = Spectral.w i + Spectral.angleField θ i +
      (Tail.complete n f i + U i))
    (hf : ∀ p : Tail.Pair n, ‖Tail.ratios (Tail.complete n f) p‖ ≤ q.x)
    (hc : ∀ p : Tail.Pair n, Tail.ratios z p ≠ 0 ∧
      ‖Tail.ratios z p‖ ≤ R ∧ |(Tail.ratios z p).arg| ≤ b)
    (hfourth : ((n:ℝ)*q.x)^2 * Spectral.energy (Tail.complete n f) ≤ q.F^2)
    (hangle : Angular θ τ q.t S)
    (hr : 0 ≤ ξ) (hr' : ξ^2 = Tail.mean (fun i ↦ (Tail.radial U i)^2))
    (hw : 0 ≤ W) (hw' : W^2 = Spectral.V (Tail.edgeReal U))
    (hcenter : Spectral.energy U ≤ (1.253*W+0.708*ξ)^2) :
    (n:ℝ)^2*((∑ p : Tail.Pair n, 2 * Real.log ‖Tail.ratios z p‖) - Box.V f) ≤
      (n:ℝ)^2 * Tail.mean (fun i ↦ Box.T f i * Tail.radial U i) +
      q.F^2/2 + q.twice*((1+q.t)*(n*S) + q.x*(1.253*(n*W)+0.708*(n*ξ))) -
      q.A*(n*S)^2 - q.B*(n*W)^2 + q.C*(n*ξ)^2 := by
  have hn₀ : (0:ℝ) < n := by positivity
  have hF : q.x^2 * energy (complete n f) ≤ (q.F / n)^2 := by
    rw [div_pow, le_div_iff₀ (by positivity)]
    exact le_trans (le_of_eq (by ring)) hfourth
  have hX := Frozen.fourth_bound hf (sizeSq_ratios _).le hF
  rw [div_pow, le_div_iff₀ (by positivity), mul_comm] at hX
  exact priced_log_fourth hn hm hq rates ha hu hp hz hf hc hX hangle hr hr' hw hw' hcenter

end Erdos1045.Filters
