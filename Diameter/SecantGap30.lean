module

public import Diameter.Defs
public import Diameter.SecantBoxes30
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser30Data
import Diameter.MatrixLoser30Group0

/-!
# Absolute comparison target for the order-30 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order30

open SecantMatrix.Loser30 (gap)

noncomputable def target : ℝ := (GridTrial.target 30 : ℝ) + Real.log ((30 : ℝ)^30)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 30⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch0 : List.all [480, 240] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [480, 240] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 15 code))) -
      ((GridTrial.target 30 : ℝ) + Real.log ((30 : ℝ)^30)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 15 code)) / ((30 : ℕ) : ℝ)^30) ≤
    ((gap code + GridTrial.target 30 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 30 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 30) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order30
