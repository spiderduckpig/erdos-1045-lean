module

public import Diameter.Defs
public import Diameter.SecantBoxes22
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser22Data
import Diameter.MatrixLoser22Group4

/-!
# Absolute comparison target for the order-22 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order22

open SecantMatrix.Loser22 (gap)

noncomputable def target : ℝ := (GridTrial.target 22 : ℝ) + Real.log ((22 : ℝ)^22)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 22⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch0 : List.all [56, 184, 104, 216, 48, 88] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch1 : List.all [92, 52, 24, 80, 40, 32] checkGap = true := by decide +kernel

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch2 : List.all [12, 16] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [56, 184, 104, 216, 48, 88] ++ [92, 52, 24, 80, 40, 32] ++ [12, 16] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, gapBatch1, gapBatch2, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 11 code))) -
      ((GridTrial.target 22 : ℝ) + Real.log ((22 : ℝ)^22)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 11 code)) / ((22 : ℕ) : ℝ)^22) ≤
    ((gap code + GridTrial.target 22 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 22 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 22) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order22
