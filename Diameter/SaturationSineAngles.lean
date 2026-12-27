module

public import Diameter.SaturationBlocks
public import Diameter.ConvexForce
import Diameter.BuildAfterMatrixRoot68

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Fin.NatCast
open scoped Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (o : ContactOrder (diameterGraph z) n)

/-- Contact vectors in the original scale. -/
def vec (k : ℕ) : ℂ := z (o.source k) - z (o.target k)

theorem norm_vec (k : ℕ) : ‖vec o k‖ = 2 := o.adj k

theorem vec_ne (k : ℕ) : vec o k ≠ 0 :=
  norm_pos_iff.mp (by rw [norm_vec]; norm_num)

theorem vec_neg (k : ℕ) : vec o (k+n) = -vec o k := by
  rw [vec,vec,Nat.cast_add,half_cast,o.source_half,o.target_half,neg_sub]

theorem vec_det (ho : BoundaryOrder z) {i j : ℕ} (hij : i < j) (hj : j < n) :
    0 < planeDet (vec o i) (vec o j) := by
  apply o.first_det ho
  · rwa [Fin.lt_def,slot_val (hij.trans hj).le,slot_val hj.le]
  · rwa [slot_val hj.le]

/-- The half-turn is lifted to the real line starting at zero. -/
def angle (k : ℕ) : ℝ :=
  planeTurn (vec o 0) (vec o (k%n)) + ((k/n : ℕ) : ℝ) * π

theorem angle_period (k : ℕ) : angle o (k+n) = angle o k + π := by
  rw [angle,angle,Nat.add_mod_right,Nat.add_div_right _ (Nat.pos_of_ne_zero (NeZero.ne n)),
    Nat.cast_add,Nat.cast_one]
  ring

theorem angle_zero : angle o 0 = 0 := by simp [angle,planeTurn_self]

theorem angle_end : angle o n = π := by
  simpa only [angle_zero,zero_add] using angle_period o 0

theorem angle_turn {k : ℕ} (hk : k ≤ n) : angle o k = planeTurn (vec o 0) (vec o k) := by
  rcases hk.eq_or_lt with h|h
  · subst k
    have he : vec o n = -vec o 0 := by simpa only [zero_add] using vec_neg o 0
    rw [angle_end,he,planeTurn_neg (vec_ne o 0)]
  · simp only [angle,Nat.mod_eq_of_lt h,Nat.div_eq_of_lt h,Nat.cast_zero,zero_mul,add_zero]

theorem angle_coe {k : ℕ} (hk : k ≤ n) :
    (angle o k : Real.Angle) = (vec o k).arg - (vec o 0).arg := by
  rw [angle_turn o hk,planeTurn_coe]

theorem angle_mem (ho : BoundaryOrder z) {k : ℕ} (hk : k < n) :
    0 ≤ angle o k ∧ angle o k < π := by
  rcases Nat.eq_zero_or_pos k with h|h
  · rw [h,angle_zero]
    exact ⟨le_rfl,Real.pi_pos⟩
  rw [angle_turn o hk.le]
  have hh := planeTurn_pos (vec_det o ho h hk)
  exact ⟨hh.1.le,hh.2⟩

theorem angle_lt (ho : BoundaryOrder z) {i j : ℕ} (hij : i < j) (hj : j ≤ n) :
    angle o i < angle o j := by
  have hi := angle_mem o ho (hij.trans_le hj)
  rcases hj.eq_or_lt with h|h
  · rw [h,angle_end]
    exact hi.2
  have hh := angle_mem o ho h
  have hc : ((angle o j - angle o i : ℝ) : Real.Angle) = (vec o j).arg - (vec o i).arg := by
    rw [Real.Angle.coe_sub,angle_coe o h.le,angle_coe o (hij.trans h).le,
      sub_sub_sub_cancel_right]
  exact sub_pos.mp (turn_bounds_of_det_pos hc (vec_det o ho hij h)
    (by linarith) (by linarith [Real.pi_pos])).1

/-- Translation-free normalized directions coincide with the complex
exponentials of the lifted angles, including the antipode. -/
theorem vec_normalized {k : ℕ} (hk : k ≤ n) :
    vec o k / vec o 0 = Complex.exp ((angle o k : ℂ) * Complex.I) := by
  have ha : (angle o k : Real.Angle) = (vec o k / vec o 0).arg := by
    rw [Complex.arg_div_coe_angle (vec_ne o k) (vec_ne o 0),angle_coe o hk]
  have he := complex_eq_norm_exp_of_angle ha
  rw [norm_div,norm_vec,norm_vec,div_self (by norm_num : (2 : ℝ) ≠ 0),
    Complex.ofReal_one,one_mul] at he
  exact he

end Erdos1045.Sine
