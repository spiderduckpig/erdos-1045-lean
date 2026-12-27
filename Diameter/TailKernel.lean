module

public import Diameter.Defs
public import Diameter.TailMultiplier
public import Diameter.TailHarmonic

/-!
# Exact multiplier representation of the real cosine kernel
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Spectral

variable {n : ℕ} [NeZero n]

/-- Use the canonical isomorphism to put a list on the cyclic group. -/
def grid {α : Type*} (f : Fin n → α) (i : ZMod n) : α :=
  f ((ZMod.finEquiv n).symm i)

@[simp] theorem grid_apply {α : Type*} (f : Fin n → α) (i : Fin n) :
    grid f (ZMod.finEquiv n i) = f i := by simp [grid]

theorem finEquiv_val (i : Fin n) : (ZMod.finEquiv n i).val = i.val := by
  cases n with
  | zero => exact i.elim0
  | succ n => rfl

theorem finEquiv_cast (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
  rw [← finEquiv_val i, ZMod.natCast_zmod_val]

theorem sum_grid (f : Fin n → ℝ) : (∑ i, grid f i) = ∑ i, f i :=
  Equiv.sum_comp (ZMod.finEquiv n).symm.toEquiv f

theorem first_eq_hat (f : Fin n → ℝ) : first f = hat (realList (grid f)) 1 := by
  rw [first, hat_apply, Complex.ofReal_inv, Complex.ofReal_natCast]
  congr 1
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
  change phase i * (f i : ℂ) = w (-(ZMod.finEquiv n i * 1)) * realList (grid f) (ZMod.finEquiv n i)
  rw [mul_one, realList, grid_apply, phase, finEquiv_cast, w]

theorem wave_exp (d : ℤ) (k : ZMod n) :
    w ((d : ZMod n) * k) =
      Complex.exp ((Box.wave n k.val d : ℂ) * Complex.I) := by
  have h : (d : ZMod n) * k = ((d * (k.val : ℤ) : ℤ) : ZMod n) := by
    rw [Int.cast_mul, Int.cast_natCast, ZMod.natCast_zmod_val]
  rw [w, h, ZMod.stdAddChar_coe]
  unfold Box.wave Box.angle
  congr 1
  push_cast
  ring

theorem kernel_exp (he : Even n) (d : ℤ) :
    (2 : ℂ) * (Box.kernel n d : ℂ) =
      ∑ k : ZMod n, (Box.gamma n k.val : ℂ) * w ((d : ZMod n) * k) := by
  let F : ZMod n → ℂ := fun k => (Box.gamma n k.val : ℂ) * w ((d : ZMod n) * k)
  have hpair : (∑ k, (F k + F (-k))) = (∑ k, F k) + ∑ k, F k := by
    rw [sum_add_distrib]
    exact congrArg ((∑ k, F k) + ·) (Equiv.sum_comp (Equiv.neg _) F)
  change (2 : ℂ) * (Box.kernel n d : ℂ) = ∑ k, F k
  apply mul_left_cancel₀ (two_ne_zero' ℂ)
  rw [two_mul (∑ k, F k), ← hpair, Box.kernel, Complex.ofReal_sum, mul_sum, mul_sum]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun i => ?_
  let k := ZMod.finEquiv n i
  have hv : k.val = i.val := finEquiv_val i
  change 2 * (2 * ((Box.gamma n i.val / 2 * Real.cos (Box.wave n i.val d) : ℝ) : ℂ)) =
    F k + F (-k)
  unfold F
  rw [gamma_neg he, mul_neg, w_neg, wave_exp, hv, ← Complex.exp_neg,
    Complex.ofReal_mul, Complex.ofReal_cos, Complex.ofReal_div, Complex.ofReal_ofNat]
  have hc := Complex.two_cos (Box.wave n i.val d : ℂ)
  rw [neg_mul] at hc
  rw [← mul_add, ← hc]
  ring

theorem hat_synthesis (F : ZMod n → ℂ) (k : ZMod n) :
    hat (fun i => ∑ j, F j * w (i * j)) k = F k := by
  have he : (fun i => ∑ j, F j * w (i * j)) =
      ZMod.dft.symm (fun j => (n : ℂ) * F j) := by
    funext i
    simp only [ZMod.invDFT_apply, smul_eq_mul, Finset.mul_sum]
    refine sum_congr rfl fun j _ => ?_
    rw [mul_left_comm (ZMod.stdAddChar _), inv_mul_cancel_left₀ (NeZero.ne (n : ℂ)),
      mul_comm j i, mul_comm (F j), w]
  rw [he, hat, ZMod.dft.apply_symm_apply, inv_mul_cancel_left₀ (NeZero.ne (n : ℂ))]

theorem T_synthesis (he : Even n) (f : Fin n → ℝ) (i : ZMod n) :
    realList (grid (Box.T f)) i =
      ∑ k : ZMod n, (Box.gamma n k.val : ℂ) * hat (realList (grid f)) k * w (i * k) := by
  obtain ⟨a, rfl⟩ := (ZMod.finEquiv n).surjective i
  rw [realList, grid_apply, Box.T, Box.potential]
  simp only [Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_ofNat, Complex.ofReal_natCast,
    hat_apply, Finset.mul_sum, Finset.sum_mul]
  rw [sum_comm (s := (univ : Finset (ZMod n)))]
  refine Fintype.sum_equiv (ZMod.finEquiv n).toEquiv _ _ fun j => ?_
  let d : ℤ := (a.val : ℤ) - j.val
  have hd : (d : ZMod n) = ZMod.finEquiv n a - ZMod.finEquiv n j := by
    simp [d, finEquiv_cast]
  have hmat : 2 * (n : ℂ) * ((Box.matrix n a j : ℂ) * (f j : ℂ)) =
      (n : ℂ)⁻¹ * ((2 : ℂ) * (Box.kernel n d : ℂ)) * f j := by
    unfold Box.matrix
    rw [Complex.ofReal_div, Complex.ofReal_pow, Complex.ofReal_natCast]
    unfold d
    have hn := NeZero.ne (n : ℂ)
    field_simp
  rw [hmat, kernel_exp he, Finset.mul_sum, Finset.sum_mul]
  refine sum_congr rfl fun k _ => ?_
  change _ = (Box.gamma n k.val : ℂ) *
    ((n : ℂ)⁻¹ * (w (-(ZMod.finEquiv n j * k)) * realList (grid f) (ZMod.finEquiv n j))) *
    w (ZMod.finEquiv n a * k)
  rw [hd, sub_mul, sub_eq_add_neg, w_add, realList, grid_apply]
  ring

theorem hat_T (he : Even n) (f : Fin n → ℝ) (k : ZMod n) :
    hat (realList (grid (Box.T f))) k =
      (Box.gamma n k.val : ℂ) * hat (realList (grid f)) k := by
  rw [show realList (grid (Box.T f)) = _ from funext (T_synthesis he f)]
  exact hat_synthesis _ k

end Erdos1045.Tail
