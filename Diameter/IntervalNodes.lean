module

public import Diameter.Defs
public import Diameter.IntervalPixels
public import Diameter.IntervalDirection
import Diameter.BuildGroup0174

@[expose] public section

namespace Erdos1045.GridAngle.Ticks

open scoped Fin.NatCast
open Real

/-- Two unsigned words per root of unity, with offset 10^9. -/
def node (p j : ℕ) : Cell :=
  ⟨((((p >>> (64*j)) &&& 0xffffffff) : ℕ) : ℤ) - S,
   ((((p >>> (64*j + 32)) &&& 0xffffffff) : ℕ) : ℤ) - S⟩

def unitBox (n j : ℕ) : CQI :=
  let q : ℚ := 2*j/(n : ℚ)
  CQI.cis ((QI.pi.scale (QI.reducePi q)).round (10^15)) 26

theorem unitBox_sound {n : ℕ} [NeZero n] (j : Fin n) :
    (unitBox n j.val).Holds (regular n j) := by
  let q : ℚ := 2*j.val/(n : ℚ)
  have h := ((QI.holds_pi.scale (QI.reducePi q)).round (10^15) (by decide))
  have h₁ := h.cos 26
  have h₂ := h.sin 26
  rw [QI.reducePi_eq, Real.cos_sub_int_mul_two_pi] at h₁
  rw [QI.reducePi_eq, Real.sin_sub_int_mul_two_pi] at h₂
  have he : (q : ℝ) * π = 2 * π * j.val / (n : ℝ) := by
    simp only [q, Rat.cast_div, Rat.cast_mul, Rat.cast_ofNat, Rat.cast_natCast]
    ring
  rw [he] at h₁ h₂
  rw [regular_eq_exp, mul_comm Complex.I, CQI.Holds, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]
  exact ⟨h₁, h₂⟩

def fits (p : ℤ) (a : QI) : Prop := p - 1 ≤ a.floorLo S ∧ a.ceilHi S ≤ p + 1

instance (p : ℤ) (a : QI) : Decidable (fits p a) := by unfold fits; infer_instance

theorem fits.sound {p : ℤ} {a : QI} {x : ℝ} (hf : fits p a) (ha : a.Holds x) :
    Near p x := by
  have h₁ : (p : ℝ) - 1 ≤ a.floorLo S := by exact_mod_cast hf.1
  have h₂ : (a.ceilHi S : ℝ) ≤ p + 1 := by exact_mod_cast hf.2
  exact ⟨h₁.trans (ha.scaled S).1, (ha.scaled S).2.trans h₂⟩

def nodesOK (p n : ℕ) : Prop :=
  QI.allN (fun j ↦ decide (fits (node p j).x (unitBox n j).re ∧
    fits (node p j).y (unitBox n j).im)) n = true

instance (p n : ℕ) : Decidable (nodesOK p n) := by unfold nodesOK; infer_instance

variable {n p : ℕ} [NeZero n]

theorem nodesOK.sound (h : nodesOK p n) (j : Fin n) :
    (node p j.val).Holds (regular n j) := by
  obtain ⟨h₁, h₂⟩ := of_decide_eq_true (QI.allN_iff.mp h j.val j.isLt)
  exact ⟨h₁.sound (unitBox_sound j).1, h₂.sound (unitBox_sound j).2⟩

theorem nodesOK.box (h : nodesOK p n) {j : ℕ} (hj : j < n) :
    (node p j).box.Holds (regular n (j : Fin n)) := by
  have hv := (h.sound (j : Fin n)).box
  rw [Fin.val_cast_of_lt hj] at hv
  exact hv

def Cell.flip (v : Bool) (q : Cell) : Cell := if v then ⟨q.x, -q.y⟩ else q

theorem Cell.Holds.flip {z : ℂ} {c : Cell} (h : c.Holds z) (v : Bool) :
    (c.flip v).Holds (GridAngle.flip v z) := by
  cases v
  · exact h
  · refine ⟨h.1, ?_⟩
    simp only [Near, Cell.flip, ite_true, GridAngle.flip, Complex.conj_im, Int.cast_neg]
    constructor <;> linarith only [h.2.1, h.2.2]

end Erdos1045.GridAngle.Ticks
