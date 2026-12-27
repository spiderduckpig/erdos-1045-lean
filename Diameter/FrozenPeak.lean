module

public import Diameter.Defs
public import Diameter.FrozenArcBound
public import Diameter.FrozenOrigin

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real Finset
open Word (cis)
open Tail (grid ratios Pair)
open Erdos1045.Spectral (w chord chord_w chord_sub chord_reverse angleField)
open scoped Fin.NatCast

theorem norm_cis_sub (x : ℝ) : ‖cis x - 1‖ ≤ |x| := by
  have hh := sq_norm (cis x)
  rw [cis_norm] at hh
  apply le_of_sq_le_sq _ (abs_nonneg _)
  rw [sq_norm, Complex.sub_re, Complex.sub_im, Complex.one_re, Complex.one_im, sq_abs]
  rw [cis_re] at hh ⊢
  linarith only [hh, one_sub_sq_div_two_le_cos (x := x)]

theorem ratio_perturb {a x y S τ : ℝ} (ha : 0 < sin a)
    (hd : |(y - x) / 2| ≤ 0.64 * S * sin a) (hx : |x| ≤ τ) (hy : |y| ≤ τ) :
    ‖((sin (halfTurn a x y) / sin a : ℝ) : ℂ) * cis (midpoint x y) - 1‖ ≤
      0.64 * S + τ := by
  have hv : |sin (halfTurn a x y) / sin a - 1| ≤ 0.64 * S := by
    rw [div_sub_one ha.ne', abs_div, abs_of_pos ha, div_le_iff₀ ha]
    apply (abs_sin_sub_sin_le _ _).trans
    rw [halfTurn, add_sub_cancel_left]
    exact hd
  have ht : |midpoint x y| ≤ τ := by
    rw [midpoint, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [abs_add_le x y, hx, hy]
  let c := cis (midpoint x y)
  let v := sin (halfTurn a x y) / sin a
  change ‖(v : ℂ) * c - 1‖ ≤ _
  rw [show (v : ℂ) * c - 1 = ((v - 1 : ℝ) : ℂ) * c + (c - 1) by push_cast; ring]
  apply (norm_add_le _ _).trans
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, show ‖c‖ = 1 from cis_norm _, mul_one]
  exact add_le_add hv ((norm_cis_sub _).trans ht)

variable {m : ℕ} [NeZero m] {θ : Fin (2 * m) → ℝ} {τ : ℝ}

namespace AngleData

theorem short_peak (ha : AngleData θ τ) (i : ZMod (2 * m)) {k : ℕ}
    (hk : 0 < k) (hk' : 2 * k ≤ 2 * m) :
    ‖chord (angleField (grid θ)) k i‖ ≤ 0.64 * aS θ + τ := by
  have hn : 128 ≤ 2 * m := by have := ha.order; omega
  have hn' : k < 2 * m := by omega
  have hne : (k : ZMod (2 * m)) ≠ 0 := by
    intro he
    have he' := congrArg ZMod.val he
    rw [ZMod.val_natCast, Nat.mod_eq_of_lt hn', ZMod.val_zero] at he'
    omega
  have hS := aS₀ θ
  have hΩ := Tail.omega_sup θ ha.period hS (aS_sq θ).ge
  obtain ⟨j,rfl⟩ := (ZMod.finEquiv _).surjective i
  change ‖chord (fun l => direction (grid θ) l - w l) (k : ZMod (2 * m))
    (ZMod.finEquiv _ j)‖ ≤ _
  rw [chord_sub, chord_w hne, chord_direction _ _ hk hn']
  have he : ZMod.finEquiv (2 * m) (j + (k : Fin (2 * m))) = ZMod.finEquiv _ j + k := by
    rw [map_add, ← Tail.finEquiv_cast (k : Fin (2 * m)), Fin.val_natCast, ZMod.natCast_mod]
  rw [← he, grid_apply, grid_apply]
  exact ratio_perturb (Erdos1045.Spectral.sine_pos hk hn') (arc_angle hn θ j hk hk' hΩ)
    (ha.peak _) (ha.peak _)

theorem chord_peak (ha : AngleData θ τ) (a i : ZMod (2 * m)) (hne : a ≠ 0) :
    ‖chord (angleField (grid θ)) a i‖ ≤ 0.64 * aS θ + τ := by
  by_cases h : 2 * a.val ≤ 2 * m
  · simpa only [ZMod.natCast_zmod_val] using
      ha.short_peak i (Nat.pos_of_ne_zero ((ZMod.val_ne_zero a).mpr hne)) h
  have : NeZero a := ⟨hne⟩
  have hh : 2 * (-a).val ≤ 2 * m := by rw [ZMod.val_neg_of_ne_zero]; omega
  rw [← chord_reverse (angleField (grid θ)) a i]
  simpa only [ZMod.natCast_zmod_val] using
    ha.short_peak (i+a) (Nat.pos_of_ne_zero ((ZMod.val_ne_zero (-a)).mpr (neg_ne_zero.mpr hne))) hh

theorem ratio_peak (ha : AngleData θ τ) (p : Pair (2 * m)) :
    ‖ratios (angleField (grid θ)) p‖ ≤ 0.64 * aS θ + τ :=
  ha.chord_peak _ _ (Tail.pair_ne_zero p)

end AngleData

end Erdos1045.Frozen
