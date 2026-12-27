module

public import Diameter.ProjectionEntropy
public import Mathlib.Algebra.QuadraticDiscriminant
import Diameter.BuildAfterPerimeterTangent

/-!
# Weighted estimates for symmetric positive kernels

The squared row norms control the fourth moment of the image of any vector.
This yields weighted projection inequalities for both the edge and the chord
arrays, without a choice of eigenbasis or a strict positivity assumption.
All sums in this file are unnormalized.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset

variable {ι : Type*} [Fintype ι]

def act (P : ι → ι → ℝ) (x : ι → ℝ) (i : ι) : ℝ := ∑ j, P i j * x j

def form (P : ι → ι → ℝ) (x y : ι → ℝ) : ℝ := ∑ i, x i * act P y i

/-- The parameters bound the top eigenvalue and the squared row norms, respectively. -/
structure KernelBounds (P : ι → ι → ℝ) (B S : ℝ) : Prop where
  symm : ∀ i j, P i j = P j i
  pos : ∀ x, 0 ≤ form P x x
  top : ∀ x, form P x x ≤ B * ∑ i, (x i)^2
  row : ∀ i, ∑ j, (P i j)^2 ≤ S

private theorem form_lin (P : ι → ι → ℝ) (x y z : ι → ℝ) (t : ℝ) :
    form P (fun i => t * x i + y i) z = t * form P x z + form P y z := by
  simp only [form, add_mul, mul_assoc, sum_add_distrib, mul_sum]

private theorem sum2_schwarz (f g : ι → ι → ℝ) :
    (∑ i, ∑ j, f i j * g i j)^2 ≤
      (∑ i, ∑ j, (f i j)^2) * ∑ i, ∑ j, (g i j)^2 := by
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul
  · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  · exact fun i _ => sum_mul_sq_le_sq_mul_sq univ (f i) (g i)

namespace KernelBounds

variable {P : ι → ι → ℝ} {B S : ℝ} (h : KernelBounds P B S)
include h

theorem form_symm (x y : ι → ℝ) : form P x y = form P y x := by
  simp only [form, act, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [h.symm j i]
  ring

theorem schwarz (x y : ι → ℝ) :
    (form P x y)^2 ≤ form P x x * form P y y := by
  have hq (t : ℝ) : 0 ≤ form P x x * (t * t) + 2 * form P x y * t + form P y y := by
    have h₀ := h.pos (fun i => t * x i + y i)
    rw [form_lin, h.form_symm x, h.form_symm y (fun i => t * x i + y i),
      form_lin, form_lin, h.form_symm y x] at h₀
    linarith only [h₀]
  have hd := discrim_le_zero hq
  unfold discrim at hd
  linarith only [hd]

theorem act_sq_le (x : ι → ℝ) (i : ι) : (act P x i)^2 ≤ P i i * form P x x := by
  classical
  let e (j : ι) : ℝ := if j = i then 1 else 0
  have he (y : ι → ℝ) : form P e y = act P y i := by simp [form, e]
  have he' : act P e i = P i i := by simp [act, e]
  simpa only [he, he'] using h.schwarz e x

theorem act_l2 (x : ι → ℝ) : ∑ i, (act P x i)^2 ≤ B * form P x x := by
  let y := act P x
  have hxy : form P y x = ∑ i, (y i)^2 := by simp [form, y, sq]
  have hp := (h.schwarz y x).trans (mul_le_mul_of_nonneg_right (h.top y) (h.pos x))
  rw [hxy, sq, mul_comm B, mul_assoc] at hp
  rcases (show 0 ≤ ∑ i, (y i)^2 from sum_nonneg fun _ _ => sq_nonneg _).eq_or_lt with he | he
  · have hzero : form P x x = 0 := by
      have hy : ∀ i, y i = 0 := by
        intro i
        have ht : (y i)^2 ≤ ∑ j, (y j)^2 :=
          single_le_sum (f := fun j => (y j)^2) (fun _ _ => sq_nonneg _) (mem_univ i)
        nlinarith only [he, ht]
      exact sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hy i)
    change ∑ i, (y i)^2 ≤ _
    rw [← he, hzero, mul_zero]
  · exact le_of_mul_le_mul_left hp he

private theorem weighted_rows (u : ι → ℝ) :
    ∑ i, ∑ j, (P i j * u i * u j)^2 ≤ S * ∑ i, (u i)^4 := by
  let A (i j : ι) := (P i j)^2 * (u i)^4
  have hA : ∑ i, ∑ j, A i j ≤ S * ∑ i, (u i)^4 := by
    rw [mul_sum]
    refine sum_le_sum fun i _ => ?_
    unfold A
    rw [← sum_mul]
    exact mul_le_mul_of_nonneg_right (h.row i) (by positivity)
  have hswap : ∑ i, ∑ j, A j i = ∑ i, ∑ j, A i j := sum_comm
  have h₂ : ∑ i, ∑ j, 2 * (P i j * u i * u j)^2 ≤
      ∑ i, ∑ j, (A i j + A j i) := by
    refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
    unfold A
    rw [h.symm j i]
    linarith only [sq_nonneg (P i j * ((u i)^2 - (u j)^2))]
  simp only [← mul_sum, sum_add_distrib] at h₂
  rw [hswap] at h₂
  linarith only [h₂, hA]

private theorem cubic (u : ι → ℝ) :
    (form P (fun i => (u i)^3) (fun i => (u i)^3))^2 ≤ S * (∑ i, (u i)^4)^3 := by
  let f (i j : ι) := P i j * u i * u j
  let g (i j : ι) := (u i)^2 * (u j)^2
  have hfg : form P (fun i => (u i)^3) (fun i => (u i)^3) =
      ∑ i, ∑ j, f i j * g i j := by
    simp only [form, act, mul_sum]
    refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
    unfold f g
    ring
  have hgg : ∑ i, ∑ j, (g i j)^2 = (∑ i, (u i)^4)^2 := by
    rw [sq, sum_mul]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_sum]
    exact sum_congr rfl fun j _ => by unfold g; ring
  rw [hfg]
  refine (sum2_schwarz f g).trans ?_
  rw [hgg]
  exact (mul_le_mul_of_nonneg_right (h.weighted_rows u) (sq_nonneg _)).trans_eq (by ring)

/-- A diagonal bound for the square of P gives the fourth moment without
a Fourier convolution argument. -/
theorem act_l4 (x : ι → ℝ) : ∑ i, (act P x i)^4 ≤ S * (form P x x)^2 := by
  let y := act P x
  let d := ∑ i, (y i)^4
  let v (i : ι) := (y i)^3
  have he : form P v x = d := by
    refine sum_congr rfl fun i _ => ?_
    change (y i)^3 * y i = (y i)^4
    ring
  have hc := h.schwarz v x
  rw [he] at hc
  have hd : 0 ≤ d := sum_nonneg fun _ _ => by positivity
  rcases hd.eq_or_lt with hd' | hd'
  · have hy (i : ι) : y i = 0 := by
      have hu : (y i)^4 ≤ d :=
        single_le_sum (f := fun j => (y j)^4) (fun _ _ => by positivity) (mem_univ i)
      exact (pow_eq_zero_iff (by decide : (4 : ℕ) ≠ 0)).mp
        (le_antisymm (hu.trans hd'.ge) (by positivity))
    have hzero : form P x x = 0 := sum_eq_zero fun i _ => mul_eq_zero_of_right _ (hy i)
    change d ≤ _
    rw [← hd', hzero]
    simp
  · have hpow := pow_le_pow_left₀ (sq_nonneg _) hc 2
    rw [mul_pow] at hpow
    apply le_of_mul_le_mul_left _ (pow_pos hd' 3)
    change d^3 * d ≤ d^3 * (S * (form P x x)^2)
    calc
      _ = (d^2)^2 := by ring
      _ ≤ _ := hpow
      _ ≤ (S * d^3) * (form P x x)^2 :=
        mul_le_mul_of_nonneg_right (h.cubic y) (sq_nonneg _)
      _ = _ := by ring


theorem act_weight (x d : ι → ℝ) {D : ℝ} (hs : 0 ≤ S)
    (hd : ∑ i, (d i)^2 ≤ D) :
    ∑ i, d i * (act P x i)^2 ≤ Real.sqrt (D * S) * form P x x := by
  have hd₀ : 0 ≤ D := (sum_nonneg (fun _ _ => sq_nonneg _)).trans hd
  have h₁ : ∑ i, ((act P x i)^2)^2 ≤ S * (form P x x)^2 := by
    simpa only [← pow_mul] using h.act_l4 x
  have h₂ := (sum_mul_sq_le_sq_mul_sq univ d (fun i => (act P x i)^2)).trans
    (mul_le_mul hd h₁ (sum_nonneg (fun _ _ => sq_nonneg _)) hd₀)
  have h₃ := Real.le_sqrt_of_sq_le h₂
  rwa [← mul_assoc D S, Real.sqrt_mul (mul_nonneg hd₀ hs),
    Real.sqrt_sq (h.pos x)] at h₃

theorem dual (x r : ι → ℝ) {C : ℝ} (hr : ∀ i, 0 < r i) (hc : 0 ≤ C)
    (hdual : ∑ i, r i * (act P x i)^2 ≤ C * form P x x) :
    form P x x ≤ C * ∑ i, (x i)^2 / r i := by
  have ha (i : ι) : 0 ≤ (x i)^2 / r i := div_nonneg (sq_nonneg _) (hr i).le
  have hb (i : ι) : 0 ≤ r i * (act P x i)^2 := mul_nonneg (hr i).le (sq_nonneg _)
  have ha₀ := sum_nonneg (s := univ) (fun i _ => ha i)
  rcases (h.pos x).eq_or_lt with he | he
  · rw [← he]
    exact mul_nonneg hc ha₀
  have h₁ : (form P x x)^2 ≤
      (∑ i, (x i)^2 / r i) * ∑ i, r i * (act P x i)^2 := by
    apply sum_sq_le_sum_mul_sum_of_sq_le_mul
      _ (fun i _ => ha i) (fun i _ => hb i)
    intro i _
    rw [mul_pow, ← mul_assoc, div_mul_cancel₀ _ (hr i).ne']
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hdual ha₀)
  rw [sq, ← mul_assoc, mul_comm _ C] at h₂
  exact le_of_mul_le_mul_right h₂ he

/-- Squared deviation bound for the real-part projection. -/
theorem projection (x r : ι → ℝ) {M : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S)
    (hm : ∑ i, (r i - 1)^2 ≤ M) :
    form P x x ≤ (B + Real.sqrt (M * S)) * ∑ i, (x i)^2 / max 1 (r i) := by
  let d (i : ι) := max 1 (r i) - 1
  have hd : ∑ i, (d i)^2 ≤ M := by
    refine le_trans (sum_le_sum ?_) hm
    intro i _
    unfold d
    rcases le_total (r i) 1 with hi | hi
    · rw [max_eq_left hi, sub_self]
      simpa using sq_nonneg (r i - 1)
    · rw [max_eq_right hi]
  apply h.dual x (fun i => max 1 (r i)) (fun i => one_pos.trans_le (le_max_left _ _))
    (add_nonneg hb (Real.sqrt_nonneg _))
  calc
    _ = (∑ i, (act P x i)^2) + ∑ i, d i * (act P x i)^2 := by
      rw [← sum_add_distrib]
      exact sum_congr rfl fun i _ => by unfold d; ring
    _ ≤ _ := by
      rw [add_mul]
      exact add_le_add (h.act_l2 x) (h.act_weight x d hs hd)

/-- Entropy bound for the edge projection. Only the entropy of the edges is required. -/
theorem edge (x r : ι → ℝ) {V T : ℝ} (hb : 0 ≤ B) (hs : 0 ≤ S) (hv : 0 ≤ V)
    (hdiag : ∀ i, P i i ≤ V) (hr : ∀ i, 0 < r i) (ht : ∑ i, phi (r i) ≤ T) :
    form P x x ≤ (B + V * T + Real.sqrt (2 * T * S)) * ∑ i, (x i)^2 / r i := by
  have ht₀ : 0 ≤ T := (sum_nonneg (fun i _ => phi_nonneg (hr i))).trans ht
  let d (i : ι) := Real.sqrt (2 * phi (r i))
  have hd : ∑ i, (d i)^2 ≤ 2 * T := by
    calc
      _ = ∑ i, 2 * phi (r i) := sum_congr rfl fun i _ =>
        Real.sq_sqrt (mul_nonneg (by norm_num) (phi_nonneg (hr i)))
      _ ≤ _ := by rw [← mul_sum]; exact mul_le_mul_of_nonneg_left ht (by norm_num)
  have hφ : ∑ i, phi (r i) * (act P x i)^2 ≤ V * T * form P x x := by
    calc
      _ ≤ ∑ i, phi (r i) * (V * form P x x) := by
        refine sum_le_sum fun i _ => mul_le_mul_of_nonneg_left ?_ (phi_nonneg (hr i))
        exact (h.act_sq_le x i).trans (mul_le_mul_of_nonneg_right (hdiag i) (h.pos x))
      _ ≤ _ := by
        rw [← sum_mul, mul_comm V T, mul_assoc]
        exact mul_le_mul_of_nonneg_right ht (mul_nonneg hv (h.pos x))
  apply h.dual x r hr (by positivity)
  calc
    _ ≤ ∑ i, ((act P x i)^2 + phi (r i) * (act P x i)^2 + d i * (act P x i)^2) := by
      refine sum_le_sum fun i _ => ?_
      have hi := mul_le_mul_of_nonneg_right (le_one_add_phi_add_sqrt (hr i))
        (sq_nonneg (act P x i))
      simpa only [add_mul, one_mul, d] using hi
    _ ≤ _ := by
      rw [sum_add_distrib, sum_add_distrib, add_mul, add_mul]
      exact add_le_add (add_le_add (h.act_l2 x) hφ) (h.act_weight x d hs hd)

end KernelBounds

end Erdos1045.Projection
