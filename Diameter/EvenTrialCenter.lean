module

public import Diameter.Defs
public import Diameter.EvenTrialEdge

/-!
# Closing the edges of the trial

The transverse correction is a real first harmonic. It cancels the negative
first coefficient of the relative edge field, the sole obstruction to closure.
A finite Fourier primitive gives a half-periodic center displacement.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Spectral
open scoped ComplexConjugate

variable {n m : ℕ} [NeZero n]

/-- The real first harmonic that completes the specified radial increments. -/
def transverse (q : ZMod n → ℝ) (i : ZMod n) : ℝ :=
  2 * (hat (fun j => (q j : ℂ)) 1 * w i).im

theorem transverse_le (q : ZMod n → ℝ) (i : ZMod n) :
    |transverse q i| ≤ 2 * ‖hat (fun j => (q j : ℂ)) 1‖ := by
  rw [transverse, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine mul_le_mul_of_nonneg_left ((Complex.abs_im_le_norm _).trans_eq ?_) (by norm_num)
  rw [norm_mul, norm_w, mul_one]

theorem transverse_shift (q : ZMod n → ℝ) (hm : n = 2 * m) (i : ZMod n) :
    transverse q (i + (m : ZMod n)) = -transverse q i := by
  rw [transverse, transverse, w_opposite hm, mul_neg, Complex.neg_im, mul_neg]

omit [NeZero n] in
theorem one_val (hn : 2 ≤ n) : (1 : ZMod n).val = 1 := by
  simpa only [Nat.cast_one] using ZMod.val_natCast_of_lt (show 1 < n by omega)

theorem neg_one_val (hn : 2 ≤ n) : (-1 : ZMod n).val = n - 1 := by
  let : NeZero (1 : ZMod n) := ⟨one_ne_zero_of_lt (by omega)⟩
  rw [ZMod.val_neg_of_ne_zero, one_val hn]

private theorem hat_wave (c : ℂ) (k l : ZMod n) :
    hat (fun i => c * w (i * k)) l = if l = k then c else 0 := by
  rw [hat_const_mul, hat_apply]
  have he (i : ZMod n) : w (-(i * l)) * w (i * k) = w (i * (k - l)) := by
    rw [← w_add, mul_sub, sub_eq_neg_add]
  simp_rw [he]
  rw [sum_w_mul]
  by_cases hl : l = k
  · rw [hl, sub_self, ite_eq_left rfl, inv_mul_cancel₀ (NeZero.ne (n : ℂ)), mul_one,
      ite_eq_left rfl]
  · rw [ite_eq_right (sub_ne_zero.mpr (Ne.symm hl)), mul_zero, mul_zero, ite_eq_right hl]

theorem transverse_hat (q : ZMod n → ℝ) (l : ZMod n) :
    hat (fun i => (transverse q i : ℂ)) l =
      (if l = 1 then -Complex.I * hat (fun i => (q i : ℂ)) 1 else 0) +
      (if l = -1 then Complex.I * hat (fun i => (q i : ℂ)) (-1) else 0) := by
  let a := hat (fun i => (q i : ℂ)) 1
  have he : (fun i => (transverse q i : ℂ)) = fun i =>
      (-Complex.I * a) * w (i * 1) + (Complex.I * conj a) * w (i * (-1)) := by
    funext i
    apply mul_right_cancel₀ Complex.I_ne_zero
    change ((2 * (a * w i).im : ℝ) : ℂ) * Complex.I = _
    rw [← Complex.sub_conj, map_mul, conj_w, mul_one, mul_neg_one]
    calc
      _ = -(a * w i - conj a * w (-i)) * (Complex.I * Complex.I) := by
        rw [Complex.I_mul_I]; ring
      _ = _ := by ring
  rw [he, hat_add, hat_wave, hat_wave, hat_real_neg]

theorem transverse_interior (q : ZMod n → ℝ) (l : ZMod n)
    (hl : 2 ≤ l.val) (hu : l.val + 2 ≤ n) :
    hat (fun i => (transverse q i : ℂ)) l = 0 := by
  have h₁ : l ≠ 1 := by intro h; rw [h, one_val (by omega)] at hl; omega
  have h₂ : l ≠ -1 := by intro h; rw [h, neg_one_val (by omega)] at hu; omega
  rw [transverse_hat, ite_eq_right h₁, ite_eq_right h₂, add_zero]

theorem transverse_V (q : ZMod n → ℝ) : V (transverse q) = 0 := by
  calc
    _ = V (fun _ : ZMod n => (0 : ℝ)) := by
      refine V_congr _ _ fun l hl hu => ?_
      rw [transverse_interior q l hl hu]
      simp [hat_apply]
    _ = 0 := by simp [V, hat_apply]

theorem stepField_hat (p q : ZMod n → ℝ) (l : ZMod n) :
    hat (fun i => stepField n (p i) (q i)) l =
      (hat (fun i => (p i : ℂ)) l - hat (fun i => (q i : ℂ)) l * Complex.I) / n := by
  simp only [stepField, div_eq_mul_inv]
  rw [hat_mul_const, hat_sub, hat_mul_const]

theorem closed_edge (hn : 3 ≤ n) (q : ZMod n → ℝ) :
    hat (fun i => stepField n (transverse q i) (q i)) (-1) = 0 := by
  have he : (-1 : ZMod n) ≠ 1 := by
    intro h
    have hv := congrArg ZMod.val h
    rw [neg_one_val (by omega), one_val (by omega)] at hv
    omega
  rw [stepField_hat, transverse_hat, ite_eq_right he, ite_eq_left rfl]
  ring

/-- Integrate an arbitrary closed cyclic edge field by its finite Fourier expansion.
The zero-frequency coefficient of the primitive is set to zero. -/
theorem exists_primitive (d : ZMod n → ℂ) (hd : hat d 0 = 0)
    (hper : ∀ i, d (i + (m : ZMod n)) = d i) :
    ∃ C : ZMod n → ℂ, (∀ i, C (i + 1) - C i = d i) ∧ ∀ i, C (i + (m : ZMod n)) = C i := by
  let K (k : ZMod n) := hat d k / (w k - 1)
  let C (i : ZMod n) := ∑ k, K k * w (i * k)
  refine ⟨C, ?_, ?_⟩
  · intro i
    rw [← inversion d i]
    unfold C
    rw [← sum_sub_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [add_mul, one_mul, w_add]
    have hk : K k * (w k - 1) = hat d k := by
      by_cases h : k = 0
      · rw [h, w_zero, sub_self, mul_zero, hd]
      · exact div_mul_cancel₀ _ (sub_ne_zero.mpr (mt w_eq_one_iff.mp h))
    calc
      _ = K k * (w k - 1) * w (i * k) := by ring
      _ = _ := by rw [hk]
  · intro i
    unfold C
    refine sum_congr rfl fun k _ => ?_
    have he := hat_translate d m k
    rw [show (fun j => d (j + m)) = d from funext hper] at he
    rw [add_mul, w_add]
    calc
      _ = (w ((m : ZMod n) * k) * hat d k) / (w k - 1) * w (i * k) := by unfold K; ring
      _ = _ := by rw [← he]

/-- Produce the center list for any antiperiodic radial field. -/
theorem exists_center (hm : n = 2 * m) (hn : 3 ≤ n) (q : ZMod n → ℝ)
    (hq : ∀ i, q (i + (m : ZMod n)) = -q i) :
    ∃ C : ZMod n → ℂ, (∀ i, C (i + (m : ZMod n)) = C i) ∧ hat C 1 = 0 ∧
      ∀ i, chord C 1 i = stepField n (transverse q i) (q i) := by
  let e := fun i => stepField n (transverse q i) (q i)
  let d := fun i => e i * (w (i + 1) - w i)
  have hanti (i : ZMod n) : e (i + (m : ZMod n)) = -e i := by
    unfold e
    rw [transverse_shift q hm, hq]
    simp only [stepField, Complex.ofReal_neg]
    ring
  have hper (i : ZMod n) : d (i + (m : ZMod n)) = d i := by
    unfold d
    rw [hanti, add_right_comm i (m : ZMod n), w_opposite hm, w_opposite hm]
    ring
  have hzero : hat d 0 = 0 := by
    have h : hat e (-1) = 0 := closed_edge hn q
    have he : d = fun i => (w i * e i) * (w (1 : ZMod n) - 1) := by
      funext i
      unfold d
      rw [w_add]
      ring
    rw [he, hat_mul_const, hat_zero]
    simp only [hat_apply, mul_neg_one, neg_neg] at h
    rw [h, zero_mul]
  obtain ⟨C, hstep, hperiod⟩ := exists_primitive d hzero hper
  refine ⟨C, hperiod, ?_, ?_⟩
  · have ht := hat_translate C m 1
    rw [show (fun j => C (j + m)) = C from funext hperiod, mul_one, w_half hm,
      neg_one_mul] at ht
    exact neg_eq_self.mp ht.symm
  · intro i
    rw [chord, hstep]
    exact mul_div_cancel_right₀ _ (w_diff_ne (one_ne_zero_of_lt (by omega)) i)

end Erdos1045.EvenTrial
