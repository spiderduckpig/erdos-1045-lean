module

public import Diameter.SecantGap16Part01
import Diameter.BuildGroup0214

@[expose] public section

namespace Erdos1045.Secant.Order16

open SecantMatrix.Loser16 (gap)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch1 : List.all [18, 10, 4, 2, 0] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [12, 44, 20, 36, 42, 8] ++ [18, 10, 4, 2, 0] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, gapBatch1, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 8 code))) -
      ((GridTrial.target 16 : ℝ) + Real.log ((16 : ℝ)^16)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 8 code)) / ((16 : ℕ) : ℝ)^16) ≤
    ((gap code + GridTrial.target 16 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 16 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 16) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order16
