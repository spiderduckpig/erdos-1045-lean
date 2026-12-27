module

public import Diameter.Defs
public import Diameter.SecantBoxes32
public import Diameter.StationaryLog
public import Diameter.IntervalTrials
public import Diameter.MatrixLoser32Data
import Diameter.MatrixLoser32Group0

/-!
# Absolute comparison target for the order-32 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order32

open SecantMatrix.Loser32 (gap)

noncomputable def target : ℝ := (GridTrial.target 32 : ℝ) + Real.log ((32 : ℝ)^32)

def interval (code : ℕ) : QI := ⟨0, gap code + GridTrial.target 32⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 14000 in
set_option maxHeartbeats 40000000 in
private theorem gapBatch0 : List.all [960, 480] checkGap = true := by decide +kernel

theorem gaps_checked : losing.all checkGap = true := by
  have he : losing = [960, 480] := by decide +kernel
  rw [he]
  simp only [List.all_append, gapBatch0, Bool.and_true]

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 16 code))) -
      ((GridTrial.target 32 : ℝ) + Real.log ((32 : ℝ)^32)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 16 code)) / ((32 : ℕ) : ℝ)^32) ≤
    ((gap code + GridTrial.target 32 : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

theorem trial :
    ∃ z : Fin 32 → ℂ, Feasible z ∧ Real.exp target ≤ Δ z := by
  obtain ⟨hf, ht⟩ := GridTrial.witness_bound (n := 32) (by decide) (by decide) (by decide)
  refine ⟨_, hf, ?_⟩
  rw [target, Real.exp_add, Real.exp_log (by positivity)]
  rw [Nat.cast_ofNat, lt_div_iff₀ (by positivity)] at ht
  exact ht.le

end Erdos1045.Secant.Order32
