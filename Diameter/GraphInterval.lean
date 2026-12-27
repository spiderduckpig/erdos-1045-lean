module

public import Diameter.GraphPrices
public import Diameter.ProjectionMatching

/-!
# Fourier transform of the closed arc sign list

Its cyclic first difference is supported just at the two ends.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral Real
open Projection (cutSign)

variable {n : ℕ} [NeZero n]

def signs (a b : Fin n) (i : ZMod n) : ℝ := cutSign a b ((ZMod.finEquiv n).symm i)

theorem abs_signs (a b : Fin n) (i : ZMod n) : |signs a b i| = 1 := by
  rw [signs,cutSign]
  split <;> norm_num

theorem cast_val (i : Fin n) : (i.val : ZMod n) = ZMod.finEquiv n i := by
  have h : (ZMod.finEquiv n i).val = i.val := by
    cases n with
    | zero => exact i.elim0
    | succ n => rfl
  rw [← h,ZMod.natCast_zmod_val]

theorem cut_step (hn : 1 < n) (a b i : Fin n) :
    cutSign a b i - cutSign a b (i+1) = (if i = b then 2 else 0) -
      (if i = a-1 then 2 else 0) := by
  have h : i = b ↔ (i-a).val = (b-a).val := by
    rw [← Fin.ext_iff,sub_left_inj]
  have h' : i = a-1 ↔ (i+1-a).val = 0 := by
    rw [← Fin.val_zero (n := n),← Fin.ext_iff,sub_eq_zero,eq_sub_iff_add_eq]
  have he : (i+1-a).val = if (i-a).val+1 < n then (i-a).val+1 else 0 := by
    rw [show i+1-a = i-a+1 by abel,Fin.val_add_eq_ite,Fin.val_one',Nat.mod_eq_of_lt hn]
    split_ifs <;> omega
  simp only [cutSign,h,h',he]
  split_ifs <;> norm_num <;> omega

theorem signs_step (hn : 1 < n) (a b : Fin n) (i : ZMod n) :
    (signs a b i : ℂ) - signs a b (i+1) =
      (if i = ZMod.finEquiv n b then 2 else 0) -
      (if i = ZMod.finEquiv n (a-1) then 2 else 0) := by
  obtain ⟨i,rfl⟩ := (ZMod.finEquiv n).surjective i
  rw [signs,signs,← map_one (ZMod.finEquiv n),← map_add,
    RingEquiv.symm_apply_apply,RingEquiv.symm_apply_apply,← Complex.ofReal_sub,cut_step hn]
  simp only [(ZMod.finEquiv n).injective.eq_iff]
  split_ifs <;> norm_num

theorem jump_transform (hn : 1 < n) (a b : Fin n) (l : ZMod n) :
    (1-w l) * hat (fun i => (signs a b i : ℂ)) l =
      (n : ℂ)⁻¹ * (w (-(ZMod.finEquiv n b * l)) * 2 *
        (1-w (((((b-a).val + 1 : ℕ) : ZMod n)) * l))) := by
  let f := fun i => (signs a b i : ℂ)
  have he : (1-w l) * hat f l = hat (fun i => f i - f (i+1)) l := by
    rw [hat_sub,hat_translate,one_mul,sub_mul,one_mul]
  change (1-w l) * hat f l = _
  rw [he,hat_apply]
  simp only [f,signs_step hn,mul_sub,mul_ite,mul_zero,sum_sub_distrib,sum_ite_eq',mem_univ,ite_true]
  rw [Nat.cast_add,Nat.cast_one,cast_val,map_sub,map_sub,map_one]
  rw [mul_one,mul_right_comm _ (2 : ℂ),← w_add,
    show -(ZMod.finEquiv n b * l) + (ZMod.finEquiv n b - ZMod.finEquiv n a + 1) * l =
        -((ZMod.finEquiv n a - 1) * l) by ring]

theorem norm_jump (n j : ℕ) [NeZero n] :
    ‖1-w (j : ZMod n)‖ = 2 * |sine n j| := by
  rw [norm_sub_rev,w_natCast_sub_one,norm_mul,norm_mul,norm_mul,norm_phase,Complex.norm_I,
    Complex.norm_real,Real.norm_eq_abs,Complex.norm_ofNat,mul_one,mul_one]

theorem signs_mass (a b : Fin n) {j : ℕ} (hj : 0 < j) (hjn : j < n) :
    mass (signs a b) j = 8 * Real.sin (π * j * (((b-a).val : ℝ)+1)/n)^2 /
      ((n : ℝ) * sine n j)^2 := by
  have he := congrArg norm (jump_transform (by omega) a b (j : ZMod n))
  rw [norm_mul,norm_jump,abs_of_pos (sine_pos hj hjn),norm_mul,norm_inv,Complex.norm_natCast,
    norm_mul,norm_mul,norm_w,Complex.norm_ofNat,one_mul,← Nat.cast_mul,norm_jump] at he
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hv : amp (signs a b) (j : ZMod n) =
      2 * |sine n (((b-a).val + 1)*j)| / (n * sine n j) := by
    rw [amp,eq_div_iff (mul_pos hn (sine_pos hj hjn)).ne']
    rw [← div_eq_inv_mul,eq_div_iff hn.ne'] at he
    linarith only [he]
  rw [mass,power,hv,div_pow,mul_pow,sq_abs,
    show sine n (((b-a).val+1)*j) = Real.sin (π * j * (((b-a).val : ℝ)+1)/n) by
      rw [sine,Nat.cast_mul,Nat.cast_add,Nat.cast_one,mul_comm _ (j : ℝ),← mul_assoc]]
  ring

theorem signs_mean (a b : Fin n) :
    power (signs a b) 0 = (2 * (((b-a).val : ℝ)+1) / n - 1)^2 := by
  have he : ∑ i, signs a b i = 2 * (((b-a).val : ℝ)+1) - n :=
    (Equiv.sum_comp (ZMod.finEquiv n).symm.toEquiv (cutSign a b)).trans
      (Projection.sum_cutSign a b)
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  rw [power,amp,hat_zero,← Complex.ofReal_sum,he,← Complex.ofReal_natCast,
    ← Complex.ofReal_inv,← Complex.ofReal_mul,Complex.norm_real,Real.norm_eq_abs,sq_abs]
  field_simp

end Erdos1045.Radial
