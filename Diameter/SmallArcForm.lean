module

public import Diameter.SmallLossForm

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Span

open Real Finset Set Form

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq κ]

variable (A : κ → Span ι) (x : ι → ℝ)

def arcCost {n : ℕ} (k : κ) (P : Fin n → Piece ι κ) (r : ℝ) : Form ι κ :=
  let u := ∑ i : Fin n, refLoss A k (P i)
  let R := radius r u
  const (log (2 * sin (A k).a)) + sine A k +
    if r = 0 then 0 else
      const (log ((1-u)/R)/2) +
        total univ fun i : Fin n => scale (cost r u (refLoss A k (P i)))
          (const (log (r/R)) + pieceCost A k (P i))

theorem val_base (k : κ) (h : (A k).Valid x) :
    val x (remainder A x) (const (log (2*sin (A k).a)) + sine A k) =
      log (2*sin ((A k).atX x)) := by
  have hp := sin_pos_of_mem_Ioo (half_pi_mem h.1)
  have hq := sin_pos_of_mem_Ioo (half_pi_mem h.2.1)
  rw [val_add,val_const,val_sine A x k h,log_mul (by norm_num) hp.ne',
      log_mul (by norm_num) hq.ne',log_div hq.ne' hp.ne']
  ring

theorem val_arc {n : ℕ} (k : κ) (P : Fin n → Piece ι κ) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (h : ∀ k, (A k).Valid x) (hp : ∀ i : Fin n, (P i).H.Valid A x)
    (hU : ∑ i : Fin n, refLoss A k (P i) < 1)
    (he : d^2 = (2 * sin ((A k).atX x))^2 *
      (1 - ∑ i : Fin n, actualLoss A x k (P i))) :
    log d ≤ val x (remainder A x) (arcCost A k P r) := by
  have ha (i : κ) := half_pi_mem (h i).1
  have hz (i : κ) := half_pi_mem (h i).2.1
  let u (i : Fin n) := refLoss A k (P i)
  let t (i : Fin n) := actualLoss A x k (P i)
  have hu (i : Fin n) : 0 < u i :=
    loss_pos (ha _) (ha _) (ha _) (hp i).1 (ha k)
  have ht (i : Fin n) : 0 < t i :=
    loss_pos (hz _) (hz _) (hz _) (hp i).2.1 (hz k)
  have hD := mul_pos zero_lt_two (sin_pos_of_mem_Ioo (hz k))
  unfold arcCost
  split_ifs with hr₀
  · rw [val_add,val_zero,add_zero,val_base A x k (h k)]
    exact loss_zero_price hd hD he (sum_nonneg fun i _ => (ht i).le)
  · have hr' := hr.lt_of_ne' hr₀
    have hl := tangent (s := univ) (t := t) (u := u) hd hD he (fun i _ => ht i)
      (fun i _ => hu i) hU hr'
    apply hl.trans
    rw [val_add,val_base A x k (h k),val_add,val_const,val_total,← add_assoc]
    refine add_le_add_right (sum_le_sum fun i _ => ?_) _
    rw [val_scale,val_add,val_const,sub_eq_add_neg]
    have hc : 0 ≤ cost r (∑ i, u i) (u i) :=
      div_nonneg (mul_nonneg hr (hu i).le) (mul_nonneg zero_le_two (sub_nonneg.mpr hU.le))
    exact mul_le_mul_of_nonneg_left (add_le_add_right (val_piece A x k (P i) h (hp i)) _) hc

def crossCost (i j : κ) (r : ℝ) : Form ι κ :=
  let a := (A i).a
  let b := (A j).a
  let u := three a b
  let R := radius r u
  let v := fun k => (A i).v k + (A j).v k
  if r = 0 then 0 else
    const (log ((1-u)/R)/2) + scale (cost r u u)
      (const (log (r/R)) - sine A i - sine A j +
        scale (sin (a+b)/cos (a+b)) (lin v) + scale (V (a+b) (π/3)) (sq v))

theorem val_cross (i j : κ) {r d : ℝ} (hr : 0 ≤ r) (hd : 0 < d)
    (h : ∀ k, (A k).Valid x)
    (h₀ : (A i).a + (A j).a < π/2) (h₁ : (A i).atX x+(A j).atX x ≤ π/3)
    (h₂ : three (A i).a (A j).a < 1)
    (he : d^2 = 1 - three ((A i).atX x) ((A j).atX x)) :
    log d ≤ val x (remainder A x) (crossCost A i j r) := by
  let a := (A i).a
  let b := (A j).a
  let z := (A i).atX x
  let w := (A j).atX x
  have ha : 0 < a := (h i).1.1
  have hb : 0 < b := (h j).1.1
  have hz : 0 < z := (h i).2.1.1
  have hw : 0 < w := (h j).2.1.1
  have hh : z+w < π/2 := h₁.trans_lt (by linarith [pi_pos])
  have hU := three_pos ha hb h₀
  have hT := three_pos hz hw hh
  unfold crossCost
  split_ifs with hr₀
  · rw [val_zero]
    simpa using loss_zero_price hd zero_lt_one (T := three z w) (by simpa using he) hT.le
  have ht := three_tangent hd he hT hU h₂ (hr.lt_of_ne' hr₀)
  apply ht.trans
  rw [val_add,val_const,val_scale]
  refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ (div_nonneg (mul_nonneg hr hU.le)
    (mul_nonneg zero_le_two (sub_nonneg.mpr h₂.le)))) _
  have hc := C_upper (show a+b ∈ Ioo 0 (π/2) from ⟨add_pos ha hb,h₀⟩)
    (show z+w ∈ Ioo 0 (π/2) from ⟨add_pos hz hw,hh⟩)
    (show π/3 ∈ Ioo 0 (π/2) from ⟨by positivity,by linarith [pi_pos]⟩) h₁
  have hv : dot (fun k => (A i).v k + (A j).v k) x = z+w-(a+b) := by
    simp only [dot,add_mul,sum_add_distrib,z,w,a,b,atX]
    ring
  simp only [val_add,val_sub,val_const,val_scale,val_sine A x _ (h _),val_lin,val_sq,hv]
  rw [three_log hz hw hh ha hb h₀]
  have h₃ := sin_pos_of_mem_Ioo (half_pi_mem (h i).1)
  have h₄ := sin_pos_of_mem_Ioo (half_pi_mem (h j).1)
  have h₅ := sin_pos_of_mem_Ioo (half_pi_mem (h i).2.1)
  have h₆ := sin_pos_of_mem_Ioo (half_pi_mem (h j).2.1)
  unfold B
  simp only [a,b,z,w] at *
  rw [log_div h₃.ne' h₅.ne',log_div h₄.ne' h₆.ne',
    log_div h₅.ne' h₃.ne',log_div h₆.ne' h₄.ne']
  linarith

end Erdos1045.Sine.Span
