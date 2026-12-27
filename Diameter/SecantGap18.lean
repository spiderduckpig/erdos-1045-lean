module

public import Diameter.Defs
public import Diameter.SecantBoxes18
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser18Data
import Diameter.MatrixLoser18Group7

/-!
# Absolute comparison target for the order-18 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order18

open SecantMatrix.Loser18 (gap)

noncomputable def target : ℝ := (GridTrial.target 18 : ℝ) + Real.log ((18 : ℝ)^18)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 18⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch0 : List.all [24, 52, 44, 76, 40, 12] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch1 : List.all [84, 20, 82, 36, 16, 42] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch2 : List.all [74, 38, 170, 34, 8, 18] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch3 : List.all [10, 4, 2, 0] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [24, 52, 44, 76, 40, 12] ++ [84, 20, 82, 36, 16, 42] ++ [74, 38, 170, 34, 8, 18] ++ [10, 4, 2, 0] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, gapBatch1, gapBatch2, gapBatch3, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 9 code))) -
      ((GridTrial.target 18 : ℝ) + Real.log ((18 : ℝ)^18)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 9 code)) / ((18 : ℕ) : ℝ)^18) ≤
    ((gap code + GridTrial.target 18 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 18 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 18) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order18
