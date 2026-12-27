module

public import Diameter.Defs
public import Diameter.OddSlotsBasic

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Perimeter.Uniform

variable {a b x y : ℝ}

theorem slot_ratio (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hxy : y * b ≤ x) :
    y * (F a - F b) ≤ x * (G a - G b) := by
  obtain ⟨hg, hf, hr⟩ := slot_moments ha hab hb
  rcases le_total y 0 with hy | hy
  · exact (mul_nonpos_of_nonpos_of_nonneg hy hf).trans (mul_nonneg hx hg)
  · exact (mul_le_mul_of_nonneg_left hr hy).trans
      ((mul_assoc _ _ _).symm.trans_le (mul_le_mul_of_nonneg_right hxy hg))

theorem slot_hinge (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) (hx : 0 ≤ x) :
    hinge x (min b (5*x)) ≤ hinge x (min a (5*x)) := by
  have h := slot_ratio (le_min ha (by positivity)) (min_le_min_right (5*x) hab)
    ((min_le_left _ _).trans hb) hx
    (show 0.2 * min b (5*x) ≤ x by linarith only [min_le_right b (5*x)])
  unfold hinge
  linarith only [h]

theorem slot_hinge_end (x : ℝ) : hinge x (5*x) = -(1-5*x)^4/60 := by
  unfold hinge F G
  ring

theorem slot_base_coeff (_hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    0 ≤ 0.08417 - 0.8545*x + (0.57775 + 0.75*x)*x := by
  nlinarith [sq_nonneg x]

theorem slot_base (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    base x b ≤ base x a := by
  have hf := (slot_moments ha hab hb).2.1
  have hr := slot_ratio ha hab hb zero_le_one (by simpa using hb : (1 : ℝ) * b ≤ 1)
  have hc := slot_base_coeff hx hx'
  have hp : 0 ≤ 0.57775 + 0.75*x := by positivity
  unfold base
  linarith only [mul_nonneg hc hf, mul_le_mul_of_nonneg_left hr (mul_nonneg hp hx),
    mul_nonneg hp hf]

theorem slot_potential (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    potential x b ≤ potential x a := by
  unfold potential
  exact add_le_add (slot_base ha hab hb hx hx')
    (mul_le_mul_of_nonneg_left (sub_le_sub (slot_hinge ha hab hb hx) le_rfl) (by norm_num))

theorem slot_nonneg (ha : 0 ≤ a) (ha' : a ≤ 1) (hx : 0 ≤ x) (hx' : x ≤ 1/4) :
    0 ≤ potential x a := by
  refine le_trans ?_ (slot_potential ha ha' le_rfl hx hx')
  have hb : base x 1 = 0 := by norm_num [base, F, G]
  rw [potential, hb, zero_add]
  apply mul_nonneg (by norm_num)
  rcases le_total 1 (5*x) with h | h
  · have hg : hinge x 1 = 0 := by norm_num [hinge, F, G]
    rw [min_eq_left h, hg, slot_hinge_end]
    linarith [show 0 ≤ (1-5*x)^4 by positivity]
  · rw [min_eq_right h, sub_self]

theorem slot_last (hx : 0 ≤ x) : potential x (3.968*x) = terminal x := by
  rw [potential, terminal, min_eq_left (by linarith : 3.968*x ≤ 5*x), slot_hinge_end]
  ring

theorem slot_majorant_nonneg (hx : 0 ≤ x) (hx' : x ≤ 1/4) (hxy : x ≤ y) :
    0 ≤ majorant x y := by
  unfold majorant
  refine add_nonneg ((slot_base_coeff hx hx').trans ?_) ?_
  · exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (by positivity))
  · exact mul_nonneg (by norm_num) (le_max_left _ _)

theorem slot_majorant (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1)
    (hx : 0 ≤ x) (hxy : (y - 0.002) * b ≤ x) :
    (F a - F b) * majorant x y ≤ potential x a - potential x b := by
  have hr := slot_ratio ha hab hb hx hxy
  have hh : max 0 (y - 0.202) * (F a - F b) ≤
      hinge x (min a (5*x)) - hinge x (min b (5*x)) := by
    rcases le_total (y - 0.202) 0 with hy | hy
    · rw [max_eq_left hy, zero_mul]
      exact sub_nonneg.mpr (slot_hinge ha hab hb hx)
    · have hbx : b ≤ 5*x := by
        linarith only [hxy, mul_nonneg hy (ha.trans hab)]
      rw [max_eq_right hy, min_eq_left (hab.trans hbx), min_eq_left hbx]
      unfold hinge
      linarith only [hr]
  unfold majorant potential base
  linarith only [mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 0.57775 + 0.75*x), hh]

end Erdos1045.OddCase
