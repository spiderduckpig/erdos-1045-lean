module

public import Diameter.Defs
public import Diameter.SecantBoxes20
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser20Data
import Diameter.MatrixLoser20Group9

/-!
# Absolute comparison target for the order-20 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order20

open SecantMatrix.Loser20 (gap)

noncomputable def target : ℝ := (GridTrial.target 20 : ℝ) + Real.log ((20 : ℝ)^20)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 20⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch0 : List.all [48, 88, 24, 52, 100, 92] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch1 : List.all [204, 44, 40, 76, 178, 172] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch2 : List.all [84, 72, 148, 82, 12, 36] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch3 : List.all [20, 68, 170, 146, 16, 74] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch4 : List.all [42, 38, 34, 8, 18, 10] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch5 : List.all [4, 2, 0] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [48, 88, 24, 52, 100, 92] ++ [204, 44, 40, 76, 178, 172] ++ [84, 72, 148, 82, 12, 36] ++ [20, 68, 170, 146, 16, 74] ++ [42, 38, 34, 8, 18, 10] ++ [4, 2, 0] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, gapBatch1, gapBatch2, gapBatch3, gapBatch4, gapBatch5, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 10 code))) -
      ((GridTrial.target 20 : ℝ) + Real.log ((20 : ℝ)^20)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 10 code)) / ((20 : ℕ) : ℝ)^20) ≤
    ((gap code + GridTrial.target 20 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 20 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 20) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order20
