module

public import Diameter.Defs
public import Diameter.TailSizes
public import Diameter.FiltersOdd

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {m n : ℕ} [NeZero n] {G v W : ℝ} {u : ZMod n → ℂ}

theorem V_first_bound (coeff : ∀ i < n, Box.gamma n i ≤ G) (hn : 6 ≤ n) (he : Even n)
    (f : Fin n → ℝ) :
    Box.V f ≤ G / 2 * (mean (fun i => f i ^ 2) - 2 * ‖first f‖ ^ 2) := by
  let F := realList (grid f)
  let W (k : ZMod n) := (G - Box.gamma n k.val) * ‖hat F k‖ ^ 2
  have hne : (1 : ZMod n) ≠ -1 := by
    intro e
    have h := congrArg ZMod.val e
    rw [EvenTrial.one_val (by omega), EvenTrial.neg_one_val (by omega)] at h
    omega
  have hs : W 1 + W (-1) ≤ ∑ k, W k := by
    have hsub : ({1, -1} : Finset (ZMod n)) ⊆ univ := subset_univ _
    have hW (k : ZMod n) : 0 ≤ W k :=
      mul_nonneg (sub_nonneg.mpr (coeff _ k.val_lt)) (sq_nonneg _)
    have hx := sum_le_sum_of_subset_of_nonneg (f := W) hsub (fun k _ _ => hW k)
    rwa [sum_pair hne] at hx
  have hzero : Box.gamma n 1 = 0 := by
    rw [Box.gamma, ite_eq_right (by simp [Box.active])]
  have hneg : ‖hat F (-1)‖ = ‖hat F 1‖ := by
    have hh : hat F (-1) = starRingEnd ℂ (hat F 1) := hat_real_neg _ _
    rw [hh, RCLike.norm_conj]
  have hall : (∑ k, W k) = G * mean (fun i => f i ^ 2) - 2 * Box.V f := by
    rw [mean_sq, V_fourier, Finset.mul_sum, ← sum_sub_distrib]
    exact sum_congr rfl fun i _ => sub_mul _ _ _
  rw [hall] at hs
  unfold W at hs
  rw [gamma_neg he (1 : ZMod n), EvenTrial.one_val (by omega), hzero, hneg] at hs
  rw [first_eq_hat]
  unfold F at hs
  linarith only [hs]

theorem Free.rms_rate (hm : n = 2*m) (hn : 6 ≤ n) (hu : Free u m)
    (hv : 0 ≤ v) (hv' : ∀ i, Box.active n i → 2 ≤ v^2 * Box.gamma n i)
    (hw : 0 ≤ W) (hw' : W^2 = V (edgeReal u)) : Frozen.RMS (transverse u) (v*W) := by
  refine ⟨mul_nonneg hv hw, ?_⟩
  rw [mean_sq, grid_transverse, mul_pow, hw', V, ← mul_div_assoc, mul_sum, sum_div]
  obtain ⟨hz,ho⟩ := free_modes (by omega : 1 < n) (hat_period_one hm hu.1) hu.2
  refine sum_le_sum fun l _ => ?_
  change power (edgeReal u) l ≤ v ^ 2 * (g n l.val * power (edgeReal u) l) / 2
  rcases Nat.even_or_odd l.val with he | he
  · rw [Filters.anti_power_even hm (edgeReal_shift hm hu.1) he]
    simp
  by_cases hl : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · have ha : Box.active n l.val := by
      refine ⟨he, ?_⟩
      obtain ⟨k,hk⟩ := he
      omega
    have h := hv' _ ha
    rw [gamma_active ha] at h
    linarith only [mul_le_mul_of_nonneg_right h (power_nonneg (edgeReal u) l)]
  have h : hat (realList (edgeReal u)) l = 0 := by
    by_cases e : l = 0
    · exact e ▸ hz
    rcases eq_one_or_neg_one e hl with e | e
    · rw [e, ho]
    · rw [e, realList_neg, ho, map_zero]
  simp [power, h]

end Erdos1045.Tail
