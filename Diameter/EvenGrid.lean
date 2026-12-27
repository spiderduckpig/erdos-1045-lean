module

public import Diameter.Defs
public import Diameter.Base
public import Diameter.Regular
public import Diameter.OddLayers
public import Diameter.BoxFourier
import Diameter.BuildAfterEvenCut

/-!
# The ordered logarithmic objective in cyclic coordinates
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Spectral

variable {n : ℕ} [NeZero n]

theorem w_fin (i : Fin n) : w (ZMod.finEquiv n i) = regular n i := by
  rw [Box.toZ, w_natCast, phase, ← Complex.exp_add, regular_eq_exp]
  congr 1
  push_cast
  ring

theorem log_grid (f : ZMod n → ℂ) (hf : Function.Injective f) :
    Real.log (Δ (f ∘ ZMod.finEquiv n)) =
      ∑ a : ZMod n, ∑ i, Real.log ‖f (i + a) - f i‖ := by
  rw [sum_comm, OddCase.log_Δ (hf.comp (ZMod.finEquiv n).injective)]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
  rw [sum_erase_eq_sub (mem_univ _), sub_self, norm_zero, Real.log_zero, sub_zero]
  refine Fintype.sum_equiv ((ZMod.finEquiv n).toEquiv.trans
    (Equiv.subRight (ZMod.finEquiv n i))) _ _ fun j => ?_
  change _ = Real.log ‖f (ZMod.finEquiv n i + (ZMod.finEquiv n j - ZMod.finEquiv n i)) -
    f (ZMod.finEquiv n i)‖
  rw [add_sub_cancel, norm_sub_rev]
  rfl

theorem log_chords (z : ZMod n → ℂ) (hz : Function.Injective z) :
    (∑ a, ∑ i, Real.log ‖chord z a i‖) = Real.log (Δ (z ∘ ZMod.finEquiv n) / (n : ℝ) ^ n) := by
  have hw : regular n = w ∘ ZMod.finEquiv n := (funext w_fin).symm
  have hp := Δ_pos_iff.mpr (hz.comp (ZMod.finEquiv n).injective)
  rw [Real.log_div hp.ne' (pow_ne_zero _ (NeZero.ne (n : ℝ))), ← Δ_regular n, hw,
    log_grid _ hz, log_grid _ w_injective, ← sum_sub_distrib]
  refine sum_congr rfl fun a _ => ?_
  rw [← sum_sub_distrib]
  refine sum_congr rfl fun i _ => ?_
  by_cases ha : a = 0
  · simp [ha]
  have h : i + a ≠ i := fun e => ha (add_left_cancel (e.trans (add_zero i).symm))
  rw [chord, norm_div, Real.log_div (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hz.ne h)))
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (w_injective.ne h)))]

end Erdos1045.EvenTrial
