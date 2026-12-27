module

public import Diameter.ConvexLowAngles
public import Diameter.ConvexLowData
import Diameter.BuildGroup0370

/-!
# Certified changes of direction at the short-chain stages

An angle limit of zero means that the corresponding layer is unrestricted.
All nonzero limits are proved using the same two bounds from the previous stage.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

open Perimeter GridAngle.Ticks

def direction (n j k : ℕ) : Input :=
  ⟨(priorD n j : ℚ) / 10000, (priorU n j : ℚ) / 10000, (ang n j k : ℚ) / 100,
    shift n j k⟩

def dirTest (n j k : ℕ) : Prop :=
  ang n j k ≤ 314 ∧ (ang n j k = 0 ∨ (priorU n j ≠ 0 ∧ LowHalf n k (direction n j k)))

instance (n j k : ℕ) : Decidable (dirTest n j k) := by unfold dirTest; infer_instance

def dirTests (n : ℕ) : Bool :=
  QI.allN (fun j => QI.allN (fun k => decide (dirTest n j (k+1))) (n/2)) (stages n)

variable {n j k : ℕ}

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 16000 in
theorem dirTests_ok (hn : n = 12 ∨ n = 14) : dirTests n = true := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem direction_ok (hn : n = 12 ∨ n = 14) (hj : j < stages n) (hk : k ∈ layers n) :
    dirTest n j k := by
  have h := QI.allN_iff.mp (dirTests_ok hn) j hj
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  obtain _ | k := k
  · omega
  exact of_decide_eq_true (QI.allN_iff.mp h k (by omega))

variable [NeZero n] {z : Fin n → ℂ}

/-- Information available when starting stage j. -/
def Prior (z : Fin n → ℂ) (j : ℕ) : Prop :=
  deficit z ≤ (priorD n j : ℝ) / 10000 ∧
  (priorU n j ≠ 0 → V z 1 1 ≤ (priorU n j : ℝ) / 10000)

theorem prior_zero (hg : Word.Gauge z) : Prior z 0 := by
  simp only [Prior, priorD, priorU, ite_true, ne_eq, not_true_eq_false,
    false_implies, and_true, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat]
  rw [deficit_eq]
  have h := mul_nonneg (Nat.cast_nonneg n) hg.2.2.le
  linarith only [h]

theorem Prior.angles (h : Prior z j) (hn : n = 12 ∨ n = 14) (hj : j < stages n)
    (ho : BoundaryOrder z) (hg : Word.Gauge z) (hz : Optimal z) :
    ∀ k ∈ layers n, 0 < ang n j k → ∀ i, |(ratio z k i).arg| ≤ (ang n j k : ℝ)/100 := by
  intro k hk ha i
  obtain ⟨hp,hs⟩ := (direction_ok hn hj hk).2.resolve_left ha.ne'
  obtain ⟨hl,hu⟩ := Finset.mem_Icc.mp hk
  have hc : nodesOK (lowCircle n) n := by
    rcases hn with rfl | rfl
    · exact lowCircle12
    · exact lowCircle14
  have hd : alignment z (regular n) ≤ ((direction n j k).D : ℝ) := by
    simpa only [deficit, direction, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h.1
  have he : V z 1 1 ≤ ((direction n j k).U : ℝ) := by
    simpa only [direction, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using h.2 hp
  simpa only [direction, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] using
    hs.angle (by omega) hl (by omega) hc ho hg hz hd he i

end Erdos1045.Cone.Low

