module

public import Diameter.SecantGap26Part01

@[expose] public section

namespace Erdos1045.Secant.Order26

open SecantMatrix.Loser26 (gap)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch1 : List.all [368, 232] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [224, 112] ++ [368, 232] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, gapBatch1, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 13 code))) -
      ((GridTrial.target 26 : ℝ) + Real.log ((26 : ℝ)^26)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 13 code)) / ((26 : ℕ) : ℝ)^26) ≤
    ((gap code + GridTrial.target 26 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 26 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 26) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order26
