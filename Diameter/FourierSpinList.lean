module

public import Diameter.FourierSpinNorm
public import Diameter.FrozenArcBound
public import Diameter.FrozenZero
import Diameter.BuildAfterEvenContactDeriv

/-!
# Mean-zero periodic angle lists
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Real Finset
open Frozen (aS aS₀ aS_sq aD kappa)
open Tail (ratios realList grid Pair)
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m] {θ : Fin (2*m) → ℝ}

theorem spinBounds_of_zero (hn : 128 ≤ 2*m)
    (hp : ∀ i, θ (i + Word.half m) = θ i) (hz : ∑ i, θ i = 0) :
    SpinBounds (grid θ) (aS θ) := by
  have hm : 64 ≤ m := by omega
  have hmean : Tail.mean θ = 0 := by rw [Tail.mean, hz, mul_zero]
  refine ⟨aS₀ θ, (Tail.sum_grid θ).trans hz, ?_, (aS_sq θ).symm, ?_⟩
  · intro i
    let N := ((2*m : ℕ) : ℝ)
    have hN : 128 ≤ N := by unfold N; exact_mod_cast hn
    have hn₀ : 0 < N := by linarith
    have hk : kappa N ≤ N/128 := by
      apply (Real.sqrt_le_iff).mpr
      have hu : 1 ≤ N/128 := by linarith
      exact ⟨by linarith, by nlinarith⟩
    apply le_of_mul_le_mul_left _ hn₀
    change N * |θ ((ZMod.finEquiv _).symm i)| ≤ N * (0.034 * aS θ)
    refine (Frozen.zero_peak hm hp hmean _).trans ?_
    have hh : 4.3 * kappa N ≤ N * 0.034 := by linarith
    simpa only [mul_assoc] using mul_le_mul_of_nonneg_right hh (aS₀ θ)
  · have hd := Frozen.zero_deficit hm hp hmean
    rw [aD, ← Tail.sum_grid (fun i ↦ θ i ^ 2)] at hd
    exact hd

private theorem list_short (hn : 128 ≤ 2*m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (i : ZMod (2*m)) {k : ℕ} (hk : 0 < k) (hk' : 2*k ≤ 2*m) :
    ‖chord (realList (grid θ)) k i‖ ≤ 0.64 * aS θ := by
  have ha : 0 < sin (π * k / (↑(2*m : ℕ) : ℝ)) := sine_pos hk (by omega)
  have hΩ := Tail.omega_sup θ hp (aS₀ θ) (aS_sq θ).ge
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv _).surjective i
  have he : ZMod.finEquiv (2*m) (j + (k : Fin (2*m))) = ZMod.finEquiv _ j + k := by
    rw [map_add, ← Tail.finEquiv_cast (k : Fin (2*m)), Fin.val_natCast, ZMod.natCast_mod]
  rw [chord, norm_div, Frozen.w_step_diff, norm_mul, norm_mul, norm_w, Frozen.cis_norm,
    norm_mul, norm_mul, Complex.norm_I, Complex.norm_of_nonneg ha.le, Complex.norm_ofNat,
    one_mul, one_mul, mul_one, realList, realList, ← he, Tail.grid_apply, Tail.grid_apply,
    ← Complex.ofReal_sub, Complex.norm_real, Real.norm_eq_abs, div_le_iff₀ (by positivity)]
  have hb := Frozen.arc_angle hn θ j hk hk' hΩ
  rw [abs_div, abs_of_pos (by norm_num : (0:ℝ) < 2)] at hb
  linarith only [hb]

theorem list_peak (hn : 128 ≤ 2*m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (a i : ZMod (2*m)) (hne : a ≠ 0) :
    ‖chord (realList (grid θ)) a i‖ ≤ 0.64 * aS θ := by
  by_cases hh : 2*a.val ≤ 2*m
  · simpa only [ZMod.natCast_zmod_val] using
      list_short hn hp i (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr hne)) hh
  have : NeZero a := ⟨hne⟩
  have hh' : 2*(-a).val ≤ 2*m := by rw [ZMod.val_neg_of_ne_zero]; omega
  rw [← chord_reverse (realList (grid θ)) a i]
  simpa only [ZMod.natCast_zmod_val] using
    list_short hn hp (i+a) (Nat.pos_of_ne_zero ((ZMod.val_ne_zero (-a)).mpr (neg_ne_zero.mpr hne))) hh'

theorem list_angle_peak (hn : 128 ≤ 2*m) (hp : ∀ i, θ (i + Word.half m) = θ i)
    (h : SpinBounds (grid θ) (aS θ)) (hs : aS θ ≤ 0.0625) (p : Pair (2*m)) :
    ‖Tail.angular θ p‖ ≤ 0.0422 := by
  refine (angle_pointwise (h.angle_limit hs) p.val.1 p.val.2).trans ?_
  linarith only [hs, list_peak hn hp _ p.val.2 (Tail.pair_ne_zero p)]

end Erdos1045.Spectral
