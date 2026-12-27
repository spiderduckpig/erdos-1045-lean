module

public import Diameter.GraphSeed
public import Diameter.StationaryBalance

/-! # Transporting the stationary equations to contact slots -/

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary

variable {n : ℕ}

theorem linear_ordered (z x : Fin n → ℂ) :
    Secant.linear z x = ∑ i, ∑ j, (x i * (2 / (z i - z j))).re := by
  rw [Secant.linear, ← logForce_pairing]
  simp only [logForce, map_sum, Complex.conj_conj, Finset.mul_sum, Complex.re_sum]

variable [NeZero n] {z : Fin n → ℂ} {c : List ℕ} (s : Sine.Seed z c)

def slotLift (v : Fin n → ℂ) (i : Fin n) : ℂ := v (s.σ.symm i) * s.scale

theorem slots_sub (hd : s.reflect = false) (i j : Fin n) :
    s.slotsFn i - s.slotsFn j = (z (s.σ i) - z (s.σ j)) / s.scale := by
  simp only [Sine.Seed.slotsFn, hd, Bool.false_eq_true, ite_false, ← sub_div,
    sub_sub_sub_cancel_right]

theorem slotLinear (hd : s.reflect = false) (v : Fin n → ℂ) :
    Secant.linear z (slotLift s v) = Secant.linear s.slotsFn v := by
  rw [linear_ordered, linear_ordered, ← Equiv.sum_comp s.σ]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Equiv.sum_comp s.σ]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp only [slotLift, Equiv.symm_apply_apply, slots_sub s hd, div_div_eq_mul_div]
  congr 1
  ring

theorem slots_contact_iff (hd : s.reflect = false) (i j : Fin n) :
    ‖s.slotsFn i - s.slotsFn j‖ = 1 ↔ ‖z (s.σ i) - z (s.σ j)‖ = 2 := by
  rw [slots_sub s hd, norm_div, s.scale_norm]
  constructor <;> intro h <;> linarith

theorem slot_tangent (hd : s.reflect = false) (v : Fin n → ℂ)
    (hv : ∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 →
      ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re = 0)
    (i j : Fin n) (h : ‖z i - z j‖ = 2) :
    ((z i - z j).re * (slotLift s v i - slotLift s v j).re +
      (z i - z j).im * (slotLift s v i - slotLift s v j).im) = 0 := by
  have h' := hv (s.σ.symm i) (s.σ.symm j) ((slots_contact_iff s hd _ _).2 (by simpa using h))
  rw [slots_sub s hd, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
    div_div_eq_mul_div, sub_mul] at h'
  change ((slotLift s v i - slotLift s v j) / (z i - z j)).re = 0 at h'
  rw [Complex.div_re, Complex.normSq_eq_norm_sq, h] at h'
  linarith only [h']

theorem stationary_slots_of_linear (hd : s.reflect = false) {e : Edges n} {l : Fin n → ℝ}
    (hlin : ∀ x, Secant.linear z x = Secant.contactLinear z x e l)
    (hc : Secant.Contacts z e)
    (v : Fin n → ℂ) (hv : ∀ i j, ‖s.slotsFn i - s.slotsFn j‖ = 1 →
      ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re = 0) :
    (∑ i, ∑ j ∈ Finset.Iio i, ((v i - v j) / (s.slotsFn i - s.slotsFn j)).re) = 0 := by
  have h : Secant.linear s.slotsFn v = 0 := by
    rw [← slotLinear s hd, hlin, Secant.contactLinear]
    refine Finset.sum_eq_zero fun k _ => ?_
    unfold Secant.chord
    rw [slot_tangent s hd v hv _ _ (hc k), mul_zero, zero_div]
  unfold Secant.linear at h
  simp only [← Finset.mul_sum] at h
  exact (mul_eq_zero.mp h).resolve_left (by norm_num)

end Erdos1045.Stationary
