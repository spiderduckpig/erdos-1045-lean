module

public import Diameter.FourierLayer
public import Diameter.ConeLayers
public import Diameter.OddBridgeEnergy
import Diameter.BuildAfterProjectionConeG

/-!
# Covariance of the cyclic edge field

The half-grid weights count a mode and its negative, except for a half
turn when they coincide. The cross term uses the positive mode only.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Finset Perimeter OddCase
open scoped ComplexConjugate Fin.CommRing

variable {n k h : ℕ} [NeZero n]

theorem sum_cyclic_layers (f : ZMod n → ℝ) (hf : ∀ i, f (-i) = f i) :
    ∑ i, f i = f 0 + 2 * ∑ j ∈ layers n, weight n j * f (j : ZMod n) := by
  have he : ∑ i, f i = ∑ j ∈ range n, f (j : ZMod n) := by
    rw [← Fin.sum_univ_eq_sum_range]
    refine Fintype.sum_equiv (ZMod.finEquiv n).symm.toEquiv _ _ ?_
    intro i
    have hv : ((ZMod.finEquiv n).symm i).val = i.val := by
      cases n with
      | zero => exact (NeZero.ne 0 rfl).elim
      | succ n => rfl
    change f i = f (((ZMod.finEquiv n).symm i).val : ZMod n)
    rw [hv, ZMod.natCast_zmod_val]
  rw [he, sum_range_eq_add_Ico _ (NeZero.pos n), Nat.cast_zero]
  congr 1
  apply OddCase.sum_reflect_layers
  intro k hk
  have hle := (mem_Ico.mp hk).2.le
  rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, hf]

theorem sum_erase_cyclic_layers (f : ZMod n → ℝ) (hf : ∀ i, f (-i) = f i) :
    ∑ i ∈ univ.erase (0 : ZMod n), f i = 2 * ∑ j ∈ layers n, weight n j * f (j : ZMod n) := by
  rw [sum_erase_eq_sub (mem_univ _), sum_cyclic_layers f hf, add_sub_cancel_left]

theorem chord_cyclic (z : Fin n → ℂ) (k : ℕ) (i : Fin n) :
    chord (cyclic z) (k : ZMod n) (ZMod.finEquiv n i) = Cone.ratio z k i := by
  have hc : ZMod.finEquiv n (k : Fin n) = (k : ZMod n) := map_natCast _ _
  rw [chord, ← hc, ← map_add, cyclic, cyclic, RingEquiv.symm_apply_apply,
    RingEquiv.symm_apply_apply, Cone.w_finEquiv, Cone.w_finEquiv]
  rfl

theorem sum_ratio_cyclic (z : Fin n → ℂ) (k : ℕ) (F : ℂ → ℝ) :
    ∑ i, F (Cone.ratio z k i) = ∑ i, F (chord (cyclic z) (k : ZMod n) i) :=
  Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i ↦ by
    change _ = F (chord (cyclic z) (k : ZMod n) (ZMod.finEquiv n i))
    rw [chord_cyclic]

def edgeX (z : Fin n → ℂ) (h : ℕ) := reHat (chord (cyclic z) 1) (h : ZMod n)
def edgeY (z : Fin n → ℂ) (h : ℕ) := imHat (chord (cyclic z) 1) (h : ZMod n)
def edgeZ (z : Fin n → ℂ) (h : ℕ) := (edgeX z h * conj (edgeY z h * Complex.I)).re

def covX (z : Fin n → ℂ) (h : ℕ) := (n : ℝ)^2 * weight n h * ‖edgeX z h‖^2
def covY (z : Fin n → ℂ) (h : ℕ) := (n : ℝ)^2 * weight n h * ‖edgeY z h‖^2
def covZ (z : Fin n → ℂ) (h : ℕ) := (n : ℝ)^2 * weight n h * edgeZ z h

def cov (z : Fin n → ℂ) (h : ℕ) (a b : ℝ) :=
  (n : ℝ)^2 * weight n h * covariance (cyclic z) (h : ZMod n) a b

theorem cov_eq (z : Fin n → ℂ) (h : ℕ) (a b : ℝ) :
    cov z h a b = a^2 * covX z h + 2*a*b * covZ z h + b^2 * covY z h := by
  unfold cov covariance covX covZ covY edgeZ edgeX edgeY
  ring

theorem covX_nonneg (z : Fin n → ℂ) (h : ℕ) : 0 ≤ covX z h :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (weight_pos _ _).le) (sq_nonneg _)

theorem covY_nonneg (z : Fin n → ℂ) (h : ℕ) : 0 ≤ covY z h :=
  mul_nonneg (mul_nonneg (sq_nonneg _) (weight_pos _ _).le) (sq_nonneg _)

theorem edgeZ_sq_le (z : Fin n → ℂ) (h : ℕ) :
    edgeZ z h ^ 2 ≤ ‖edgeX z h‖^2 * ‖edgeY z h‖^2 := by
  have hv := pow_le_pow_left₀ (abs_nonneg _)
    (Complex.abs_re_le_norm (edgeX z h * conj (edgeY z h * Complex.I))) 2
  rw [sq_abs, norm_mul, RCLike.norm_conj, norm_mul, Complex.norm_I, mul_one, mul_pow] at hv
  exact hv

theorem covZ_sq_le (z : Fin n → ℂ) (h : ℕ) : covZ z h ^ 2 ≤ covX z h * covY z h := by
  rw [covZ, covX, covY, mul_pow, mul_mul_mul_comm _ (‖edgeX z h‖^2), ← sq]
  exact mul_le_mul_of_nonneg_left (edgeZ_sq_le z h) (sq_nonneg _)

theorem cov_one (hn : 1 < n) (z : Fin n → ℂ) : covX z 1 = covY z 1 ∧ covZ z 1 = covY z 1 := by
  have he : edgeX z 1 = edgeY z 1 * Complex.I := by
    rw [edgeX, edgeY, Nat.cast_one, edge_closure _ hn]
  rw [covX, covY, covZ, edgeZ, he, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re,
    norm_mul, Complex.norm_I, mul_one]
  exact ⟨rfl, rfl⟩

theorem cov_half (z : Fin n → ℂ) (he : 2*h = n) : covZ z h = 0 := by
  have hh : -(h : ZMod n) = h := by
    apply neg_eq_of_add_eq_zero_left
    rw [← two_mul, ← Nat.cast_ofNat, ← Nat.cast_mul, he, ZMod.natCast_self]
  have hx : -(edgeX z h).im = (edgeX z h).im := by
    rw [← Complex.conj_im, edgeX, ← reHat_neg, hh]
  have hy : -(edgeY z h).im = (edgeY z h).im := by
    rw [← Complex.conj_im, edgeY, ← imHat_neg, hh]
  simp [covZ, edgeZ, show (edgeX z h).im = 0 by linarith,
    show (edgeY z h).im = 0 by linarith]

theorem cov_two (hn : 8 ≤ n) (z : Fin n → ℂ) :
    cov z 2 1 (-1) = (n : ℝ)^2 * ‖hat (cyclic z) (-1)‖^2 := by
  have h₁ := one_ne_zero_of_lt (by omega : 1 < n)
  have hv : (-1 : ZMod n).val = n-1 := by
    rw [neg_val h₁, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega)]
  have hd : ‖D (n-1) (1 : ZMod n)‖ = 1 := by
    rw [D_complement (by omega : 3 + (n-1) = n+2) (by decide) h₁]
    norm_num [D_step]
  rw [cov, covariance_eq, Complex.ofReal_one, Complex.ofReal_neg, Complex.ofReal_one,
    one_mul, neg_one_mul, ← sub_eq_add_neg, ← conj_hat_neg, RCLike.norm_conj,
    hat_chord _ h₁, Nat.cast_ofNat, show -(2 : ZMod n) + 1 = -1 by ring, hv, norm_mul,
    hd, mul_one, weight, ite_eq_right (by omega), mul_one]

end Erdos1045.Spectral
