module

public import Diameter.Defs
public import Diameter.SecantExclusion12
public import Diameter.StationaryLog
public import Diameter.MatrixLoser12Data
import Diameter.MatrixLoser12Group1

/-!
# Absolute comparison target for the order-12 exclusion tests
-/

@[expose] public section

namespace Erdos1045.Secant.Order12

open SecantMatrix.Loser12 (gap)

def trialPrice : ℚ := 25473 / 100000

noncomputable def target : ℝ := (trialPrice : ℝ) + Real.log ((12 : ℝ)^12)

def interval (code : ℕ) : QI := ⟨0, gap code + trialPrice⟩

def checkGap (code : ℕ) : Bool := Stationary.checkNormalized (box code) (interval code)

set_option maxRecDepth 10000 in
set_option maxHeartbeats 40000000 in
theorem gaps_checked : losing.all checkGap = true := by decide +kernel

theorem gap_le {code : ℕ} (hc : code ∈ losing) :
    Real.log (Δ (reference (Filters.word 6 code))) -
      ((trialPrice : ℝ) + Real.log ((12 : ℝ)^12)) ≤ (gap code : ℝ) := by
  have he : Stationary.checkNormalized (box code) (interval code) = true :=
    List.all_eq_true.mp gaps_checked _ hc
  have h := (Stationary.normalized_log (box_holds hc) he).2
  have hp := Δ_pos_iff.mpr (reference_injective hc)
  change Real.log (Δ (reference (Filters.word 6 code)) / ((12 : ℕ) : ℝ)^12) ≤
    ((gap code + trialPrice : ℚ) : ℝ) at h
  rw [Nat.cast_ofNat, Rat.cast_add, Real.log_div hp.ne' (by positivity)] at h
  linarith only [h]

end Erdos1045.Secant.Order12
