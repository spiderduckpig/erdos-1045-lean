module

public import Diameter.Defs
public import Diameter.IntervalPlain
public import Diameter.IntervalTrials
public import Diameter.IntervalAngles
public import Diameter.IntervalFinite
public import Diameter.ConeDualLegal

@[expose] public section

namespace Erdos1045.Cone.Plain

open Perimeter

def stageOK (n j : ℕ) : Prop :=
  (j = 0 ∨ 0 < prev n j true) ∧
  (input n j false).Legal n ∧ (input n j true).Legal n

instance (n j : ℕ) : Decidable (stageOK n j) := by
  unfold stageOK
  infer_instance

def Valid (n : ℕ) : Prop :=
  0 < stages n ∧ mu0 n = GridTrial.coneNum n ∧
  (prev n (stages n) false : ℚ) / 10000 = (GridAngle.table n).D ∧
  (prev n (stages n) true : ℚ) / 10000 = (GridAngle.table n).U ∧
  QI.allN (fun j ↦ decide (stageOK n j)) (stages n) = true

instance (n : ℕ) : Decidable (Valid n) := by unfold Valid; infer_instance

variable {n j : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem valid (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) : Valid n := by
  obtain ⟨m,rfl⟩ := he
  have hlo : 8 ≤ m := by omega
  have hhi : m ≤ 63 := by omega
  interval_cases m <;> decide +kernel

theorem prev_succ (n j : ℕ) (b : Bool) : prev n (j+1) b = target n j b := by
  simp [prev]

theorem prev_zero (n : ℕ) (b : Bool) : prev n 0 b = if b then 0 else n^2 * 10000 := by
  simp [prev]

theorem stages_pos (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) : 0 < stages n :=
  (valid he hl hu).1

theorem stage_ok (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hj : j < stages n) :
    stageOK n j :=
  of_decide_eq_true (QI.allN_iff.mp (valid he hl hu).2.2.2.2 j hj)

theorem legal (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) (hj : j < stages n)
    (b : Bool) : (input n j b).Legal n := by
  cases b
  · exact (stage_ok he hl hu hj).2.1
  · exact (stage_ok he hl hu hj).2.2

theorem prev_pos (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hj : j < stages n) (hj' : 0 < j) : 0 < prev n j true :=
  (stage_ok he hl hu hj).1.resolve_left hj'.ne'

theorem angle_tick (n j k : ℕ) : Plain.angle n j k ≤ 255 := by
  unfold Plain.angle SmallCaps.b
  split
  · exact Nat.and_le_right
  · exact Nat.zero_le _

theorem angle_le (_he : Even n) (_hl : 16 ≤ n) (_hu : n ≤ 126) (_hj : j < stages n)
    (k : ℕ) (_hk : k ∈ layers n) : Plain.angle n j k ≤ 314 :=
  (angle_tick n j k).trans (by decide)

theorem mu_lt (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (mu0 n : ℝ)/1000000 < Real.log (M n / (n : ℝ)^n) := by
  rw [(valid he hl hu).2.1, show (1000000 : ℝ) = 10^6 by norm_num]
  exact GridTrial.cone_lt he hl hu

theorem final_eq (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    (prev n (stages n) false : ℝ)/10000 = ((GridAngle.table n).D : ℝ) ∧
    (prev n (stages n) true : ℝ)/10000 = ((GridAngle.table n).U : ℝ) := by
  obtain ⟨_, _, hd, he', _⟩ := valid he hl hu
  rw [← hd, ← he']
  simp only [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat, and_self]

end Erdos1045.Cone.Plain
