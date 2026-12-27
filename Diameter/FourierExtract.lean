module

public import Diameter.FourierReplay

/-!
# Extracting rectangle tests from the finite replay
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

open Cone Perimeter

variable {n j k : ℕ}

theorem steps_get {l : ℕ} (hs : steps n l = true) (hj : j < l) (isU : Bool) :
    step n j isU = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    simp only [steps, Bool.and_eq_true] at hs
    rcases Nat.eq_or_lt_of_le (show j ≤ l by omega) with he|hl
    · rw [he]
      cases isU
      · exact hs.1.1
      · exact hs.1.2
    exact ih hs.2 hl

theorem cells_get {l : ℕ} {isU : Bool} (hs : cells n j isU l = true)
    (hk : 0 < k) (hu : k ≤ l) :
    cell n k (Plain.prev n j true) (Plain.angle n j k) (Plain.input n j isU) isU = true := by
  induction l with
  | zero => omega
  | succ l ih =>
    rw [cells, Bool.and_eq_true] at hs
    rcases hu.eq_or_lt with he|hl
    · rw [he]
      exact hs.1
    exact ih hs.2 (by omega)

theorem replay_get (hr : replay n = true) (hj : j < Plain.stages n)
    (isU : Bool) (hk : k ∈ layers n) :
    let w := Plain.input n j isU
    w.splits.all (splitOK n) = true ∧ Plain.angle n j k ≤ 157 ∧
    Secant.Rectangle.Check (x w n k).interval (i w n k).interval (e w n k).interval
      (t w n k isU).interval (radius n k (Plain.prev n j true)).interval
      (height (Plain.angle n j k)).interval = true := by
  have hs := steps_get (n := n) hr hj isU
  rw [step, Bool.and_eq_true] at hs
  have hc := cells_get hs.2 (mem_layers.mp hk).1 (mem_layers.mp hk).2
  rw [cell, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨hs.1,hc⟩

end Erdos1045.Spectral.Prices
