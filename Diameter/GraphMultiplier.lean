module

public import Diameter.GraphModes

/-!
# The real and imaginary coefficients in the linear force
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Radial

open Finset Spectral
open scoped ComplexConjugate Real

variable {n j : ℕ} [NeZero n]

def shift (n j : ℕ) : ℝ := (u n (j-1) - u n (j+1)) / 2

def scale (n j : ℕ) : ℝ := g n j * ((u n (j-1) + u n (j+1)) / 2)

omit [NeZero n] in
theorem shift_eq (hj : 2 ≤ j) (hjn : j+2 ≤ n) :
    shift n j = -Real.cos (π*j/n) := by
  have hs := (sine_pos (by decide : 0 < 1) (show 1 < n by omega)).ne'
  rw [shift,u,u,← sub_div,sine,sine,Nat.cast_add,Nat.cast_one,Nat.cast_sub (by omega),Nat.cast_one,
    mul_sub,mul_one,mul_add,mul_one,sub_div (π * (j : ℝ)) π n,add_div,Real.sin_sub,Real.sin_add]
  rw [sine,Nat.cast_one,mul_one] at hs ⊢
  field_simp
  ring

omit [NeZero n] in
theorem scale_nonneg (hj : 2 ≤ j) (hjn : j+2 ≤ n) :
    0 ≤ scale n j :=
  mul_nonneg (g_nonneg _ _) (div_nonneg (add_nonneg
    (u_pos (by omega : 0 < j-1) (by omega : j-1 < n)).le
    (u_pos (by omega : 0 < j+1) (by omega : j+1 < n)).le) (by norm_num))

theorem scale_reflect (hj : 2 ≤ j) (hjn : j+2 ≤ n) :
    scale n (n-j) = scale n j := by
  rw [scale,scale,g_reflect (by omega),
    show n-j-1 = n-(j+1) by omega,show n-j+1 = n-(j-1) by omega,
    u_reflect (by omega),u_reflect (by omega),add_comm]

omit [NeZero n] in
theorem scale_le (hj : 2 ≤ j) (hjn : j+2 ≤ n) : scale n j ≤ j / ((j : ℝ) + 1) := by
  have h₁ : (1 : ℝ) < j := by exact_mod_cast (show 1 < j by omega)
  have h₂ : (j : ℝ) + 1 < n := by exact_mod_cast (show j + 1 < n by omega)
  have h₃ : (0 : ℝ) < n := by linarith
  have hu := u_pos (by omega : 0 < j+1) (by omega : j+1 < n)
  have hv := u_pos (by omega : 0 < j-1) (by omega : j-1 < n)
  have h₄ := u_lower (by omega : 0 < j+1) (by omega : j+1 < n)
  have h₅ := u_lower (by omega : 0 < j-1) (by omega : j-1 < n)
  rw [Nat.cast_add,Nat.cast_one,div_le_iff₀ h₃] at h₄
  rw [Nat.cast_sub (by omega),Nat.cast_one,div_le_iff₀ h₃] at h₅
  have ha : g n j * u n (j-1) ≤ ((j : ℝ)-1)/(j+1) := by
    rw [g,ite_eq_left ⟨hj,hjn⟩]
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left h₄ (sub_nonneg.mpr h₁.le)]
  have hb : g n j * u n (j+1) ≤ 1 := by
    rw [g,ite_eq_left ⟨hj,hjn⟩]
    field_simp
    linarith only [h₅,h₁]
  rw [scale,mul_div_assoc',mul_add]
  calc
    _ ≤ (((j : ℝ)-1)/(j+1) + 1)/2 := by linarith
    _ = _ := by field_simp; ring

theorem hat_field_pos (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hln : l.val+2 ≤ n) :
    hat (field z) l * phase n l.val =
      ((n * g n l.val * u n (l.val-1) : ℝ) : ℂ) * hat (chord z 1) l := by
  have h := u_pos (by omega : 0 < l.val+1) (by omega : l.val+1 < n)
  have h' := u_pos (by omega : 0 < l.val-1) (by omega : l.val-1 < n)
  have hu : (u n (l.val+1) : ℂ) ≠ 0 := by exact_mod_cast h.ne'
  have hv : (u n (l.val-1) : ℂ) ≠ 0 := by exact_mod_cast h'.ne'
  have hn : (n : ℂ) ≠ 0 := NeZero.ne _
  rw [hat_field,val_add_one (by omega),kernel_D (by omega) (by omega),hat_edge z (by omega),
    g,ite_eq_left ⟨hl,hln⟩]
  push_cast
  field_simp
  ring

theorem hat_field_neg (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hln : l.val+2 ≤ n) :
    conj (hat (field z) (-l)) * phase n l.val =
      -((n * g n l.val * u n (l.val+1) : ℝ) : ℂ) * conj (hat (chord z 1) (-l)) := by
  have hl' : l ≠ 0 := fun h => by rw [h,ZMod.val_zero] at hl; omega
  have hval := neg_val hl'
  have hp := hat_field_pos z (by omega : 2 ≤ (-l).val) (by omega)
  rw [hval,g_reflect (by omega),show n-l.val-1 = n-(l.val+1) by omega,u_reflect (by omega)] at hp
  have he := congrArg (conj : ℂ → ℂ) hp
  simp only [map_mul,Complex.conj_ofReal,conj_phase] at he
  have he' : (phase n (n-l.val))⁻¹ = -phase n l.val := by
    apply mul_left_cancel₀ (phase_ne_zero n (n-l.val))
    rw [mul_inv_cancel₀ (phase_ne_zero _ _), mul_neg,← phase_add,Nat.sub_add_cancel (by omega),
      phase_self,neg_neg]
  rw [he',mul_neg] at he
  rw [neg_mul]
  simpa only [neg_neg] using congrArg Neg.neg he

/-- Exact linearized force at an interior harmonic, indexed by the vertex
rather than the edge midpoint. -/
theorem reHat_field_interior (z : ZMod n → ℂ) {l : ZMod n} (hl : 2 ≤ l.val)
    (hln : l.val+2 ≤ n) :
    reHat (field z) l * phase n l.val =
      ((n * g n l.val * shift n l.val : ℝ) : ℂ) * reHat (chord z 1) l +
      ((n * scale n l.val : ℝ) : ℂ) * (imHat (chord z 1) l * Complex.I) := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℂ) ≠ 0)
  rw [← mul_assoc,two_reHat,add_mul,hat_field_pos z hl hln,hat_field_neg z hl hln,
    conj_hat_neg,hat_re_add_im,shift,scale]
  push_cast
  ring

end Erdos1045.Radial
