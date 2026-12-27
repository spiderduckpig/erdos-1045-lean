module

public import Diameter.Defs
public import Diameter.BoxTrial
public import Diameter.BoxClass
public import Diameter.BoxPrices
public import Diameter.OddCellDefs
public import Diameter.TailScale

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

namespace Concentration

open Box.Green

def lower (v : ℝ) := 0.26537 - 1.199 * v - 27 * v ^ 2

def coarse (v r c : ℝ) :=
  0.20562 - 1.233 * v + 19 * v ^ 2 + r ^ 2 / 12 - 0.159 * c ^ 2

def fine (v r c : ℝ) :=
  0.12338 - 1.233 * v + 35 * v ^ 2 + (0.15 - 14 * v ^ 2) * r ^ 2 -
    0.0025 * c ^ 2 + 11 / 30 * (1 - r) * (c + (1 - r))

variable {v r c : ℝ} {m : ℕ}

theorem coarse_constraints (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (hr : 0 ≤ r) (hr' : r ≤ 0.93) (h : lower v < coarse v r c) :
    0.82 < r ∧ c < 0.306 := by
  unfold lower coarse at h
  have h₁ : v ^ 2 ≤ (1 / 128) * v := by
    simpa [sq] using mul_le_mul_of_nonneg_right hv' hv
  constructor
  · by_contra! ht
    linarith only [h, hv', h₁, sq_nonneg c, pow_le_pow_left₀ hr ht 2]
  · by_contra! ht
    linarith only [h, hv', h₁, pow_le_pow_left₀ hr hr' 2,
      pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 0.306) ht 2]

theorem fine_corner (hv : 0 ≤ v) (hv' : v ≤ 1 / 128)
    (hr : 0.82 ≤ r) (hr' : r ≤ 0.93) (hc : c ≤ 0.306) :
    fine v r c ≤ lower v := by
  have hc' : fine v r c ≤ fine v r 0.306 := by
    have h : 0 ≤ 11 / 30 * (1 - r) - 0.0025 * (c + 0.306) := by
      linarith only [hr', hc]
    unfold fine
    linarith only [mul_nonneg (sub_nonneg.mpr hc) h]
  have h₁ : 48 ≤ 62 - 14 * r ^ 2 := by
    linarith only [pow_le_pow_left₀ (by linarith : 0 ≤ r) hr' 2]
  have h₂ : 0 ≤ (62 - 14 * r ^ 2) * (1 / 128 + v) - 0.034 := by
    linarith only [hv, mul_le_mul_of_nonneg_right h₁
      (by positivity : 0 ≤ 1 / 128 + v)]
  have h₃ : fine v r 0.306 - lower v ≤ fine (1 / 128) r 0.306 - lower (1 / 128) := by
    unfold fine lower
    linarith only [mul_nonneg (sub_nonneg.mpr hv') h₂]
  have h₄ : fine (1 / 128) r 0.306 - lower (1 / 128) ≤ 0 := by
    unfold fine lower
    linarith only [hr', mul_nonneg (sub_nonneg.mpr hr) (sub_nonneg.mpr hr')]
  exact hc'.trans (sub_nonpos.mp (h₃.trans h₄))

theorem ratio_lower (hv : 0 ≤ v) (hv' : v ≤ 1 / 128) (hr : 0 ≤ r)
    (h : lower v < coarse v r c) (h' : lower v < fine v r c) : 0.93 < r := by
  by_contra! hle
  obtain ⟨h₁,h₂⟩ := coarse_constraints hv hv' hr hle h
  exact h'.not_ge (fine_corner hv hv' h₁.le hle h₂.le)

theorem trial_precise (hm : 64 ≤ m) :
    0.26537 - 1.199 * (1 / ((2*m : ℕ) : ℝ)) < Box.score (Word.canonical m) := by
  have h := Box.trial_sum (k := 7) (m := m) (by omega) (by omega)
  apply lt_of_lt_of_le _ h
  have h₀ : 0 ≤ (m : ℝ)⁻¹ := by positivity
  norm_num [sum_range_succ]
  linarith only [h₀]

theorem lower_of_loss (hm : 64 ≤ m) {s : Fin (2*m) → Bool} (h : Box.loss s ≤ 27) :
    lower (1 / ((2*m : ℕ) : ℝ)) < Box.V (Box.field s) := by
  have hn : 0 < ((2*m : ℕ) : ℝ) := by positivity
  have hh : Box.score (Word.canonical m) - Box.score s ≤ 27 / ((2*m : ℕ) : ℝ) ^ 2 := by
    rw [le_div_iff₀ (by positivity), mul_comm]
    exact h
  change lower _ < Box.score s
  unfold lower
  rw [div_pow, one_pow, ← mul_div_assoc (27 : ℝ), mul_one]
  linarith only [trial_precise hm, hh]

end Concentration

end Erdos1045.Tail
