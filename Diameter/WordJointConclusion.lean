module

public import Diameter.WordJointRefined
public import Diameter.WordGridRegion
import Diameter.BuildAfterFourierLow

/-!
# Combining a common quadratic comparison with individual exclusions
-/

@[expose] public section

namespace Erdos1045.Word

open GridAngle Secant

variable {m : ℕ} [NeZero m] {L K : PairArray (2 * m)} {a₀ v : ℝ}
  {y : Stationary.State (2 * m)}

def JointExclusion (m : ℕ) [NeZero m] : Prop :=
  ∀ (s : Fin (2 * m) → Bool) (z : Fin (2 * m) → ℂ),
    Localized s grid mid z (table (2 * m)).tau (table (2 * m)).delta
      (angles (2 * m)) (radii (2 * m)) →
    (∑ i, ∑ j, Secant.Joint.mat m i j * Secant.sign s i * Secant.sign s j) <
      (GridTrial.target (2 * m) : ℝ) → ¬ Optimal z

theorem selects_of_joint (hl : 11 ≤ m) (hu : m ≤ 16) (hr : GridRegion m)
    (hc : JointExclusion m)
    (he : ∀ x ∈ Secant.Joint.remaining m, Excluded m x) : Selects m := by
  intro s z hz h
  apply h.balanced_small hz (by omega) hu
  intro x hx
  rcases Secant.Joint.refined_compare hl hu hx with hrem | hb
  · exact he x hrem
  · exact fun z' h' hz' => hc _ _ (hr.localized hz' h') hb hz'

theorem description_of_joint (hl : 11 ≤ m) (hu : m ≤ 16)
    (hn : NoLong m) (hr : GridRegion m) (hw : GridWinner m y L K a₀ v)
    (hc : JointExclusion m)
    (he : ∀ x ∈ Secant.Joint.remaining m, GridLoser m x) :
    Description (m := m) (Stationary.points y) :=
  description_secant (by omega) hn
    (selects_of_joint hl hu hr hc (fun x hx => (he x hx).excluded hr)) hr hw

end Erdos1045.Word
