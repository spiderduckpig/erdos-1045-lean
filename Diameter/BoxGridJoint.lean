module

public import Diameter.Defs
public import Diameter.RegularLocal
public import Diameter.ConeSubsetBest
public import Diameter.WordJointConclusion
public import Diameter.SecantJoint

/-!
# Joint comparisons from the local bounds at orders 22 through 32
-/

@[expose] public section

namespace Erdos1045.Box

open Word

variable {m : ℕ} [NeZero m] {y : Stationary.State (2 * m)}
  {L K : Secant.PairArray (2 * m)} {a₀ v : ℝ}

theorem description_of_joint_checked (hl : 11 ≤ m) (hu : m ≤ 16)
    (hw : GridWinner m y L K a₀ v)
    (hc : Secant.Joint.Checked m)
    (he : ∀ x ∈ Secant.Joint.remaining m, GridLoser m x) :
    Description (m := m) (Stationary.points y) := by
  obtain ⟨h, hr⟩ := local_target (by omega : 8 ≤ m) hu (Cone.subset_best (by omega) hu)
  have hj : JointExclusion m := fun _ _ hz ht => Secant.joint_exclusion hl hu hc hz ht
  exact description_of_joint hl hu (h.noLong (by omega) (by omega)) hr hw hj he

end Erdos1045.Box
