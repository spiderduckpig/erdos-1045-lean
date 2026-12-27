module

public import Diameter.Defs
public import Diameter.ConeDualDefs
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Linarith
import Diameter.BuildAfterFourierRadius

/-!
# A rational minorant for the entropy of a radius

The derivative of the error has numerator `900 (r - 1)^11`.
This gives a global bound on the positive axis. Rescaling it about any
positive anchor supplies a quadratic lower support over an entire interval.
-/

@[expose] public section

namespace Erdos1045.Secant.Rectangle

open Cone Real

section Fraction

variable {α : Type*} [Field α]

def num (r : α) : α := (((175*r + 1778)*r + 3381)*r + 1484)*r + 112

def den (r : α) : α := ((((180*r + 2250)*r + 6000)*r + 4500)*r + 900)*r + 30

def weight (r : α) : α := num r / den r

end Fraction

noncomputable section

private def slope (r : ℝ) : ℝ :=
  56280 + 805140*r + 5491080*r^2 + 15594600*r^3 + 21930300*r^4 +
  14707980*r^5 + 4776240*r^6 + 640080*r^7 + 31500*r^8

private theorem den_pos {r : ℝ} (hr : 0 < r) : 0 < den r := by
  unfold den
  positivity

set_option maxHeartbeats 800000 in
private theorem deriv_weight {r : ℝ} (hr : 0 < r) :
    HasDerivAt weight (-slope r / (den r)^2) r := by
  have h := hasDerivAt_id' r
  have p := (((((((h.const_mul 175).add_const 1778).mul h).add_const 3381).mul h).add_const
    1484).mul h).add_const 112
  have q := (((((((((h.const_mul 180).add_const 2250).mul h).add_const 6000).mul h).add_const
    4500).mul h).add_const 900).mul h).add_const 30
  refine (p.div q (den_pos hr).ne').congr_deriv ?_
  dsimp only [slope, den, Pi.mul_apply, Pi.add_apply]
  ring

theorem weight_antitone {r R : ℝ} (hr : 0 < r) (hu : r ≤ R) : weight R ≤ weight r := by
  rcases hu.eq_or_lt with rfl | h
  · exact le_rfl
  let d (x : ℝ) := -slope x / den x ^ 2
  obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope weight d h
    (fun x hx ↦ (deriv_weight (hr.trans_le hx.1)).continuousAt.continuousWithinAt)
    (fun x hx ↦ deriv_weight (hr.trans hx.1))
  have hp := hr.trans hc.1
  have hd : d c ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by unfold slope; positivity)) (sq_nonneg _)
  rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hd
  exact sub_nonpos.mp hd

private def err (r : ℝ) : ℝ := phi r - weight r * (r-1)^2

private def err' (r : ℝ) : ℝ := 900*(r-1)^11 / (r * (den r)^2)

set_option maxHeartbeats 1600000 in
private theorem deriv_err {r : ℝ} (hr : 0 < r) : HasDerivAt err (err' r) r := by
  have h := (hasDerivAt_id' r).sub_const 1
  refine ((h.sub (hasDerivAt_log hr.ne')).sub ((deriv_weight hr).mul (h.pow 2))).congr_deriv ?_
  have hp := den_pos hr
  dsimp [err', weight]
  field_simp
  unfold num den slope
  ring

theorem minorant {r : ℝ} (hr : 0 < r) : weight r * (r-1)^2 ≤ phi r := by
  have hcont : ∀ {a b : ℝ}, 0 < a → ContinuousOn err (Set.Icc a b) :=
    fun ha _ hx ↦ (deriv_err (ha.trans_le hx.1)).continuousAt.continuousWithinAt
  have hmin : err 1 ≤ err r := by
    rcases lt_trichotomy r 1 with h | rfl | h
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope err err' h (hcont hr)
        (fun _ hx ↦ deriv_err (hr.trans hx.1))
      have hc0 := hr.trans hc.1
      have hn : (c-1)^11 ≤ 0 := by
        rw [pow_succ]
        exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.mpr hc.2.le)
      have hneg : err' c ≤ 0 :=
        div_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos (by norm_num) hn)
          (by positivity)
      rw [he, div_le_iff₀ (sub_pos.mpr h), zero_mul] at hneg
      exact sub_nonpos.mp hneg
    · exact le_rfl
    · obtain ⟨c, hc, he⟩ := exists_hasDerivAt_eq_slope err err' h (hcont zero_lt_one)
        (fun _ hx ↦ deriv_err (zero_lt_one.trans hx.1))
      have hc0 := zero_lt_one.trans hc.1
      have hc1 := sub_pos.mpr hc.1
      have hpos : 0 ≤ err' c := by unfold err'; positivity
      rw [he, le_div_iff₀ (sub_pos.mpr h), zero_mul] at hpos
      exact sub_nonneg.mp hpos
  rw [show err 1 = 0 by simp [err, phi]] at hmin
  exact sub_nonneg.mp hmin

theorem bounded {r R : ℝ} (hr : 0 < r) (hu : r ≤ R) :
    weight R * (r-1)^2 ≤ phi r :=
  (mul_le_mul_of_nonneg_right (weight_antitone hr hu) (sq_nonneg _)).trans (minorant hr)

theorem support {a r R : ℝ} (ha : 0 < a) (hr : 0 < r) (hu : r ≤ R) :
    weight a * (a-1)^2 + (1-1/a)*(r-a) + weight (R/a)/a^2 * (r-a)^2 ≤ phi r := by
  have he : phi r = phi a + (1-1/a)*(r-a) + phi (r/a) := by
    unfold phi
    rw [Real.log_div hr.ne' ha.ne']
    field_simp
    ring
  rw [he]
  refine add_le_add (add_le_add_left (minorant ha) _) ?_
  have e : weight (R/a)/a^2 * (r-a)^2 = weight (R/a) * (r/a-1)^2 := by
    field_simp
  rw [e]
  exact bounded (div_pos hr ha) (div_le_div_of_nonneg_right hu ha.le)

end

end Erdos1045.Secant.Rectangle
