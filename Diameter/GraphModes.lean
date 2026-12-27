module

public import Diameter.FourierProjection
import Diameter.BuildAfterFiltersDirect

/-!
# Fourier multipliers of the linearized radial force

Pairing inverse roots computes the mean of the kernel. Taking successive
differences of geometric sums then yields its action on every harmonic.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral
open scoped ComplexConjugate

variable {n : ℕ} [NeZero n]

def kernel (a : ZMod n) : ℂ := 2 / (w a - 1)

@[simp] theorem kernel_zero : kernel (0 : ZMod n) = 0 := by simp [kernel]

theorem kernel_sum : ∑ a : ZMod n, kernel a = 1 - (n : ℂ) := by
  have he (a : ZMod n) : kernel a + kernel (-a) = (if a = 0 then 2 else 0) - 2 := by
    by_cases ha : a = 0
    · simp [ha]
    have hw := w_ne_zero a
    have h : w a - 1 ≠ 0 := sub_ne_zero.mpr (mt w_eq_one_iff.mp ha)
    have h' : (w a)⁻¹ - 1 = -(w a - 1) / w a := by field_simp; ring
    rw [kernel,kernel,w_neg,h',ite_eq_right ha]
    field_simp
    ring
  have hs : ∑ a : ZMod n, kernel (-a) = ∑ a : ZMod n, kernel a :=
    Fintype.sum_equiv (Equiv.neg _) _ _ (fun _ => rfl)
  have hh := sum_congr (s₁ := univ) rfl (fun a _ => he a)
  rw [sum_add_distrib,hs,sum_sub_distrib] at hh
  simp only [sum_ite_eq',mem_univ,ite_true,sum_const,card_univ,ZMod.card,nsmul_eq_mul] at hh
  linear_combination hh / 2

theorem sum_D {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ a : ZMod n, D k a = (n : ℂ) := by
  simpa using sum_D_mul_conj_w hkn (show 0 < k by omega)

theorem kernel_moment {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ a : ZMod n, kernel a * w (a * (k : ZMod n)) = (n : ℂ) + 1 - 2*k := by
  have he (a : ZMod n) : kernel a * w (a * (k : ZMod n)) =
      kernel a + 2 * D k a - if a = 0 then 2*k else 0 := by
    by_cases ha : a = 0
    · simp [ha]
    have h : w a - 1 ≠ 0 := sub_ne_zero.mpr (mt w_eq_one_iff.mp ha)
    rw [kernel, D_eq_div _ ha, ite_eq_right ha]
    field_simp
    ring
  simp_rw [he]
  rw [sum_sub_distrib,sum_add_distrib,← mul_sum,kernel_sum,sum_D hk hkn]
  simp
  ring

theorem kernel_D {k : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) :
    ∑ a : ZMod n, kernel a * D k a = ((k : ℂ)-2)*(n-k) := by
  induction k, hk using Nat.le_induction with
  | base =>
    simp only [D_one,mul_one,kernel_sum,Nat.cast_one]
    ring
  | succ k hk ih =>
    have hd (a : ZMod n) : D (k+1) a = D k a + w (a * (k : ZMod n)) := sum_range_succ _ _
    simp_rw [hd,mul_add]
    rw [sum_add_distrib,ih (by omega),kernel_moment hk (by omega),Nat.cast_succ]
    ring

/-- For a displacement from the regular polygon the real part is the
linear component of the radial force. -/
def field (z : ZMod n → ℂ) (i : ZMod n) : ℂ :=
  ∑ a, kernel a * chord z a i

theorem hat_field (z : ZMod n → ℂ) (l : ZMod n) :
    hat (field z) l = hat z (l+1) * ∑ a : ZMod n, kernel a * D (l+1).val a := by
  have hs : hat (field z) l = ∑ a, kernel a * hat (chord z a) l := by
    simp only [hat_apply,field,mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun a _ => sum_congr rfl fun i _ => ?_
    ring
  rw [hs,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  by_cases ha : a = 0
  · simp [ha]
  rw [hat_chord z ha]
  ring

theorem hat_field_zero (z : ZMod n → ℂ) (hn : 1 < n) :
    hat (field z) 0 = hat z 1 * (1 - (n : ℂ)) := by
  rw [hat_field,zero_add,ZMod.val_one_eq_one_mod,Nat.mod_eq_of_lt hn]
  simp only [D_one,mul_one,kernel_sum]

theorem hat_field_neg_one (z : ZMod n → ℂ) : hat (field z) (-1) = 0 := by
  rw [hat_field,neg_add_cancel]
  simp

theorem hat_field_one (z : ZMod n → ℂ) (hn : 2 < n) : hat (field z) 1 = 0 := by
  have h : (1 : ZMod n).val = 1 := (ZMod.val_one_eq_one_mod n).trans (Nat.mod_eq_of_lt (by omega))
  rw [hat_field,val_add_one (by omega), h,kernel_D (by omega) (by omega)]
  norm_num

theorem reHat_field_first (z : ZMod n → ℂ) (hn : 2 < n) : reHat (field z) 1 = 0 := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [two_reHat,hat_field_one z hn,hat_field_neg_one,map_zero,zero_add,mul_zero]

end Erdos1045.Radial
