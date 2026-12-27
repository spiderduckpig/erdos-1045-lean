module

public import Diameter.BaseGreenCot
import Diameter.BuildAfterFiltersRange

/-!
# One-sided variation of the Green integrand

Write u = cot x and p = cot t. Split the cubic u²(p-2u) at p/3.
The capped part increases with u and its residual decreases. As x increases,
u decreases, giving separate bounds for positive and negative variation.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Box.Green.Trap

open Real Set Trapezoid

variable {p u v t x : ℝ}

def H (p u : ℝ) : ℝ := u^2 * (p-2*u)

def capped (p u : ℝ) : ℝ := H p (min u (p/3))

def rest (p u : ℝ) : ℝ := H p u - capped p u - 2*u

theorem H_deriv (p u : ℝ) : HasDerivAt (H p) (2*u*(p-3*u)) u := by
  convert ((hasDerivAt_id' u).pow 2).mul
    ((hasDerivAt_const u p).sub ((hasDerivAt_id' u).const_mul 2)) using 1
  · rfl
  norm_num
  ring

theorem H_inc (p : ℝ) : MonotoneOn (H p) (Icc 0 (p/3)) := by
  refine monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc _ _)
    (f' := fun u => 2*u*(p-3*u)) (continuousOn_of_forall_continuousAt
      fun u _ => (H_deriv p u).continuousAt) (fun u _ => (H_deriv p u).hasDerivWithinAt) ?_
  intro u hu
  have h := interior_subset hu
  exact mul_nonneg (mul_nonneg zero_le_two h.1) (by linarith [h.2])

theorem H_dec (hp : 0 ≤ p) : AntitoneOn (H p) (Ici (p/3)) := by
  refine antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici _)
    (f' := fun u => 2*u*(p-3*u)) (continuousOn_of_forall_continuousAt
      fun u _ => (H_deriv p u).continuousAt) (fun u _ => (H_deriv p u).hasDerivWithinAt) ?_
  intro u hu
  have h : p/3 ≤ u := interior_subset hu
  exact mul_nonpos_of_nonneg_of_nonpos (by linarith) (by linarith)

theorem capped_inc (hp : 0 ≤ p) (hu : 0 ≤ u) (huv : u ≤ v) :
    capped p u ≤ capped p v := by
  have h : 0 ≤ p/3 := by positivity
  exact H_inc p ⟨le_min hu h, min_le_right _ _⟩ ⟨le_min (hu.trans huv) h, min_le_right _ _⟩
    (min_le_min_right _ huv)

theorem rest_dec (hp : 0 ≤ p) (huv : u ≤ v) : rest p v ≤ rest p u := by
  unfold rest capped
  refine sub_le_sub ?_ (by linarith)
  rcases le_total v (p/3) with h | h
  · rw [min_eq_left h, min_eq_left (huv.trans h), sub_self, sub_self]
  rw [min_eq_right h]
  rcases le_total u (p/3) with h' | h'
  · rw [min_eq_left h', sub_self]
    exact sub_nonpos.mpr (H_dec hp (le_refl (p/3)) h h)
  rw [min_eq_right h']
  exact sub_le_sub (H_dec hp h' h huv) le_rfl

def rise (t x : ℝ) := -sin t * capped (cot t) (cot x)
def fall (t x : ℝ) := cos t + sin t * rest (cot t) (cot x)

theorem csc_eq (hx : x ∈ Ioc 0 L) : 1 / sin x ^ 2 = 1 + cot x ^ 2 := by
  have hs := (sin_pos hx).ne'
  rw [cot_eq_cos_div_sin]
  field_simp
  nlinarith [sin_sq_add_cos_sq x]

theorem F_deriv (ht : t ∈ Ioc 0 L) (hx : x ∈ Ioc 0 L) :
    HasDerivAt (F t) (rise t x - fall t x) x := by
  convert ((cot_deriv hx).const_mul (cos t)).sub
    (((cot_deriv hx).pow 2).const_mul (sin t)) using 1
  · rfl
  simp only [Nat.cast_ofNat, Nat.reduceSub, pow_one, csc_eq hx]
  unfold rise fall rest H
  rw [← sin_mul_cot ht]
  ring

theorem F_control (ht : t ∈ Ioc 0 L) :
    Control (F t) (rise t) (fall t) t L := by
  have sub : Icc t L ⊆ Ioc 0 L := fun _ hx => ⟨ht.1.trans_le hx.1, hx.2⟩
  refine ⟨continuousOn_of_forall_continuousAt fun _ hx =>
    (F_deriv ht (sub hx)).continuousAt, ?_, ?_, fun _ hx =>
      F_deriv ht (sub (mem_Icc_of_Ioo hx))⟩
  · intro x hx y hy hxy
    exact mul_le_mul_of_nonpos_left (capped_inc (cot_nonneg ht) (cot_nonneg (sub hy))
      (cot_anti (sub hx) (sub hy) hxy)) (neg_nonpos.mpr (sin_pos ht).le)
  · intro x hx y hy hxy
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (rest_dec (cot_nonneg ht)
      (cot_anti (sub hx) (sub hy) hxy)) (sin_pos ht).le)

theorem rise_diff (ht : t ∈ Ioc 0 L) : rise t L - rise t t = cos t * cot t ^ 2 / 27 := by
  have hp := cot_nonneg ht
  unfold rise capped H
  rw [cot_L, min_eq_left (by positivity : 0 ≤ cot t / 3),
    min_eq_right (by linarith : cot t / 3 ≤ cot t), ← sin_mul_cot ht]
  ring

theorem fall_diff (ht : t ∈ Ioc 0 L) :
    fall t L - fall t t = cos t * (2 + 28 * cot t ^ 2 / 27) := by
  have hp := cot_nonneg ht
  unfold fall rest capped H
  rw [cot_L, min_eq_left (by positivity : 0 ≤ cot t / 3),
    min_eq_right (by linarith : cot t / 3 ≤ cot t), ← sin_mul_cot ht]
  ring

theorem F_left (ht : t ∈ Ioc 0 L) : F t t = 0 := by
  rw [F, ← sin_mul_cot ht]
  ring

theorem F_right (t : ℝ) : F t L = 0 := by simp [F, cot_L]

theorem F_sandwich (ht : t ∈ Ioc 0 L) (hx : x ∈ Icc t L) :
    0 ≤ F t x ∧ F t x ≤ cos t * cot x := by
  have hx' : x ∈ Ioc 0 L := ⟨ht.1.trans_le hx.1, hx.2⟩
  have hc := cot_anti ht hx' hx.1
  have hs := (sin_pos ht).le
  have hu := cot_nonneg hx'
  rw [F, ← sin_mul_cot ht, sq, ← mul_assoc]
  exact ⟨sub_nonneg.mpr (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hc hs) hu),
    sub_le_self _ (mul_nonneg (mul_nonneg hs hu) hu)⟩

def primitive (t x : ℝ) := cos t * log (sin x) + sin t * (cot x + x)

theorem primitive_deriv (t : ℝ) (hx : x ∈ Ioc 0 L) :
    HasDerivAt (primitive t) (F t x) x := by
  convert (((hasDerivAt_sin x).log (sin_pos hx).ne').const_mul (cos t)).add
    (((cot_deriv hx).add (hasDerivAt_id' x)).const_mul (sin t)) using 1
  · rfl
  rw [F, csc_eq hx, ← cot_eq_cos_div_sin]
  ring

theorem integral_F (ht : t ∈ Ioc 0 L) :
    (∫ x in t..L, F t x) = 2 * K t + cos t * log 2 := by
  have hd (x : ℝ) (hx : x ∈ Icc t L) : HasDerivAt (primitive t) (F t x) x :=
    primitive_deriv t ⟨ht.1.trans_le hx.1, hx.2⟩
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.2
    (continuousOn_of_forall_continuousAt fun x hx => (hd x hx).continuousAt)
    (fun x hx => hd x (mem_Icc_of_Ioo hx)) ((F_control ht).integrable ht.2)]
  rw [primitive, primitive, cot_L, show sin L = 1 from sin_pi_div_two, log_one, K,
    log_mul two_ne_zero (sin_pos ht).ne', ← sin_mul_cot ht]
  unfold L
  ring

end Erdos1045.Box.Green.Trap
