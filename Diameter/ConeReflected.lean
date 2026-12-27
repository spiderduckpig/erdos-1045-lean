module

public import Diameter.ConeReflection
public import Diameter.WordCorrelation
public import Diameter.FourierEdge

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Spectral Word
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

/-- Identify the reference polygon in the two cyclic indexing conventions. -/
theorem w_finEquiv (i : Fin n) : w (ZMod.finEquiv n i) = regular n i := by
  have hv : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact i.elim0
    | succ n => rfl
  have he : ZMod.finEquiv n i = (i.val : ZMod n) := by
    rw [← hv, ZMod.natCast_zmod_val]
  rw [he, w_natCast, phase, ← Complex.exp_add, regular_eq_exp]
  congr 1
  push_cast
  ring

theorem hat_one (z : Fin n → ℂ) :
    hat (z ∘ (ZMod.finEquiv n).symm) 1 = (n : ℂ)⁻¹ * correlation z := by
  rw [hat_apply, ← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change w (-(ZMod.finEquiv n i * 1)) * z ((ZMod.finEquiv n).symm (ZMod.finEquiv n i)) = _
  rw [mul_one, ← conj_w, w_finEquiv, RingEquiv.symm_apply_apply, mul_comm]

theorem hat_neg_one (z : Fin n → ℂ) :
    hat (z ∘ (ZMod.finEquiv n).symm) (-1) = (n : ℂ)⁻¹ * reflectedCorrelation z := by
  rw [hat_apply, ← Equiv.sum_comp (ZMod.finEquiv n).toEquiv]
  congr 1
  refine sum_congr rfl fun i _ => ?_
  change w (-(ZMod.finEquiv n i * (-1))) * z ((ZMod.finEquiv n).symm (ZMod.finEquiv n i)) = _
  rw [mul_neg_one, neg_neg, w_finEquiv, RingEquiv.symm_apply_apply, mul_comm]

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}

/-- For the two first harmonics it suffices to work with the opposite
semichords. Those form a list in the unit disk even without matching. -/
theorem reflected_bound (hm : 4 ≤ m) (hf : Feasible z) (ho : BoundaryOrder z) :
    ‖hat (z ∘ (ZMod.finEquiv (2*m)).symm) (-1)‖ ^ 2 ≤
      0.81 * (1 - ‖hat (z ∘ (ZMod.finEquiv (2*m)).symm) 1‖ ^ 2) := by
  let d := fun i => diagonal z i / 2
  have hd (i) : diagonal d i = diagonal z i := by
    simp only [d, diagonal, add_half_twice]
    ring
  have hc : correlation d = correlation z := by
    rw [correlation_half, correlation_half]
    simp only [hd]
  have hr : reflectedCorrelation d = reflectedCorrelation z := by
    rw [reflectedCorrelation_half, reflectedCorrelation_half]
    simp only [hd]
  have hb (i : Fin (2*m)) : ‖d i‖ ≤ 1 := by
    rw [show d i = diagonal z i / 2 by rfl, norm_div, Complex.norm_ofNat]
    exact (div_le_one (by norm_num : (0 : ℝ) < 2)).mpr (hf _ _)
  have hor : ‖hat (d ∘ (ZMod.finEquiv (2*m)).symm) (-1)‖ ≤
      ‖hat (d ∘ (ZMod.finEquiv (2*m)).symm) 1‖ := by
    rw [hat_one, hat_neg_one, hc, hr, norm_mul, norm_mul]
    exact mul_le_mul_of_nonneg_left (correlation_strict (by omega) ho).le (norm_nonneg _)
  have h := reflected_power (show 6 < 2*m by omega)
    (f := d ∘ (ZMod.finEquiv (2*m)).symm) (fun i => hb _) hor
  simpa only [hat_one, hat_neg_one, hc, hr] using h

end Erdos1045.Cone
