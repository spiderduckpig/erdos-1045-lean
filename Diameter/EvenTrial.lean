module

public import Diameter.Defs
public import Diameter.EvenTrialLog
public import Diameter.EvenTrialCanonical
public import Diameter.EvenTrialScore

/-!
# Quantitative trial at every even order from 128

A feasible list with prescribed opposite vectors achieves the balanced
quadratic score up to a loss of at most 0.9 / n². In particular every
optimizer has log gain over the regular polygon exceeding 0.256.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Spectral

variable {m n : ℕ}

theorem trial_vectors [NeZero m] {C : ZMod (2 * m) → ℂ} (hper : ∀ i, C (i + (m : ZMod (2 * m))) = C i)
    (i : Fin (2 * m)) :
    trial C i - trial C (i + Word.half m) = 2 * regular (2 * m) i := by
  have ht : ZMod.finEquiv (2 * m) (Word.half m) = (m : ZMod (2 * m)) := by
    rw [Box.toZ, Word.val_half]
  unfold trial sites
  rw [map_add, ht, w_opposite (n := 2 * m) (m := m) rfl, hper, w_fin]
  ring

/-- Feasible witness for every balanced word. All opposite vectors are unchanged. -/
theorem trial_witness [NeZero m] (hn : 128 ≤ 2 * m) {s : Fin (2 * m) → Bool}
    (hs : Word.Balanced s) :
    ∃ z : Fin (2 * m) → ℂ, Feasible z ∧ 0 < Δ z ∧
      (∀ i, z i - z (i + Word.half m) = 2 * regular (2 * m) i) ∧
      Box.score s - 0.9 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
        Real.log (Δ z / ((2 * m : ℕ) : ℝ) ^ (2 * m)) := by
  obtain ⟨C, hper, hb, hv, he⟩ := balanced_center hn hs
  refine ⟨trial C, hb.feasible rfl hn hper, hb.trial_pos rfl hn hper, trial_vectors hper, ?_⟩
  rw [← hv]
  exact hb.trial_lower rfl hn hper he

/-- The log maximum dominates the canonical balanced score to second order. -/
theorem trial_large (hn : 128 ≤ 2 * m) :
    Box.score (Word.canonical m) - 0.9 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
      Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ) ^ (2 * m)) := by
  let _ : NeZero m := ⟨by omega⟩
  obtain ⟨z, hz, hp, _, h⟩ := trial_witness hn (Word.balanced_canonical (by omega))
  exact h.trans (Real.log_le_log (by positivity)
    (div_le_div_of_nonneg_right (Δ_le_M hz) (by positivity)))

theorem trial_optimal (hn : 128 ≤ 2 * m) {z : Fin (2 * m) → ℂ} (hz : Optimal z) :
    Box.score (Word.canonical m) - 0.9 / ((2 * m : ℕ) : ℝ) ^ 2 ≤
      Real.log (Δ z / ((2 * m : ℕ) : ℝ) ^ (2 * m)) := by
  rw [hz.2]
  exact trial_large hn

theorem trial_strict (hn : 128 ≤ 2 * m) :
    0.256 < Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ) ^ (2 * m)) := by
  have hN : (128 : ℝ) ≤ ((2 * m : ℕ) : ℝ) := by exact_mod_cast hn
  have h := div_le_div_of_nonneg_left (show (0 : ℝ) ≤ 0.9 by norm_num)
    (by norm_num : (0 : ℝ) < 128 ^ 2) (pow_le_pow_left₀ (by norm_num) hN 2)
  linarith only [h, score_lower hn, trial_large hn]

theorem trial_tail (hn : 4096 ≤ 2 * m) :
    0.2652 < Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ) ^ (2 * m)) := by
  refine (Box.trial_tail (by omega : 2048 ≤ m)).trans_le
    (le_trans (sub_le_sub_left ?_ _) (trial_large (by omega : 128 ≤ 2 * m)))
  exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg _)

theorem trial_bridge (hn : 128 ≤ 2 * m) :
    0.224 ≤ Real.log (M (2 * m) / ((2 * m : ℕ) : ℝ) ^ (2 * m)) :=
  le_trans (by norm_num) (trial_strict hn).le

theorem log_lt (he : Even n) (hn : 128 ≤ n) :
    0.256 < Real.log (M n / (n : ℝ) ^ n) := by
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  exact trial_strict hn

end Erdos1045.EvenTrial
