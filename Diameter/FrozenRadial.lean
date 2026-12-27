module

public import Diameter.Defs
public import Diameter.FrozenEdges
public import Diameter.FrozenFields

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

open Real
open Tail (mean mean_mul mean_const)

variable {n : ℕ} [NeZero n] {f : Fields n} {e : Edges n} {U τ : ℝ}

/-- Edge identities, including the product of the two lengths in a crossing. -/
structure EdgeData (e : Edges n) (f : Fields n) : Prop where
  transverse : ∀ i, f.p i = (n : ℝ) * ((e.R i).re - (e.R (e.flip i)).re) / 2
  product : ∀ i, |f.q i * cos (f.h i) + f.p i * sin (f.h i)| =
    (n : ℝ) * sin (π / n) / 2 * e.prod i

structure SmallAngle (n : ℕ) (U τ : ℝ) : Prop where
  pos : 0 ≤ τ
  cap : τ ≤ 0.078
  charge : (n : ℝ) * τ ^ 2 * U ≤ 0.0354

namespace EdgeData

theorem profile (h : EdgeData e f) (hb : EdgeBudget e U) (ha : SmallAngle n U τ)
    {i : Fin n} (hh : |f.h i| ≤ τ) :
    |f.q i| * 0.996 ≤ 1.571 * e.prod i + ((n : ℝ) * τ) * |e.v i| + 0.078 := by
  have h₁ : 0.996 ≤ cos (f.h i) := by
    have hw := pow_le_pow_left₀ (abs_nonneg _) (hh.trans ha.cap) 2
    rw [sq_abs] at hw
    linarith only [hw, Real.one_sub_sq_div_two_le_cos (x := f.h i)]
  have h₂ := (sin_scale hb.order).2
  have h₃ := mul_le_mul_of_nonneg_right h₂
    (show 0 ≤ e.prod i from mul_nonneg (norm_nonneg _) (norm_nonneg _))
  have h₄ : |f.p i * sin (f.h i)| ≤ ((n : ℝ) * |e.v i| + 1.985 / 2) * τ := by
    rw [abs_mul]
    exact mul_le_mul (hb.p_le (h.transverse i)) (Real.abs_sin_le_abs.trans hh)
      (abs_nonneg _) (by positivity)
  have h₅ : |f.q i * cos (f.h i)| ≤
      |f.q i * cos (f.h i) + f.p i * sin (f.h i)| + |f.p i * sin (f.h i)| := by
    simpa only [add_sub_cancel_right] using abs_sub
      (f.q i * cos (f.h i) + f.p i * sin (f.h i)) (f.p i * sin (f.h i))
  rw [h.product, abs_mul, abs_of_nonneg (by linarith only [h₁] : 0 ≤ cos (f.h i))] at h₅
  linarith only [h₃, h₄, h₅, ha.cap, mul_le_mul_of_nonneg_left h₁ (abs_nonneg (f.q i))]

theorem radial (h : EdgeData e f) (hb : EdgeBudget e U) (ha : SmallAngle n U τ)
    (hh : ∀ i, |f.h i| ≤ τ) : RMS f.q 2.05 := by
  have hv : RMS (fun i => ((n : ℝ) * τ) * |e.v i|) 0.332 := by
    refine ⟨by norm_num, ?_⟩
    simp only [mul_pow, sq_abs, mean_mul]
    have hn := hb.npos
    have hu := mul_le_mul_of_nonneg_left hb.v_sq
      (mul_nonneg (sq_nonneg (n : ℝ)) (sq_nonneg τ))
    rw [show (n : ℝ) ^ 2 * τ ^ 2 * (3.1 * U / n) = 3.1 * ((n : ℝ) * τ ^ 2 * U) by
      field_simp] at hu
    linarith only [hu, ha.charge]
  have hc : RMS (fun _ : Fin n => 0.078) 0.078 :=
    ⟨by norm_num, (mean_const _).le⟩
  have hr := ((hb.prod_rms.smul (by norm_num : (0 : ℝ) ≤ 1.571)).add hv).add hc
  have hq : RMS (fun i => 0.996 * f.q i) (0.996 * 2.05) := by
    apply RMS.mono _ (show (1.571 : ℝ) * 1.025 + 0.332 + 0.078 ≤ 0.996 * 2.05 by norm_num)
    apply hr.major
    intro i
    rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 0.996), mul_comm]
    exact h.profile hb ha (hh i)
  have he := hq.sq
  simp only [mul_pow, mean_mul] at he
  exact ⟨by norm_num, by linarith only [he]⟩

omit [NeZero n] in
theorem cross (hb : EdgeBudget e U) (ha : SmallAngle n U τ) (i : Fin n) :
    2 * 1.571 * e.u i + ((n : ℝ) * τ) * |e.v i| ≤ 3.18 * kappa n := by
  have hk := kappa_one hb.order
  have hk' := kappa_order hb.order
  have h₁ : 0 ≤ (2 * 1.571 : ℝ) ^ 2 + ((n : ℝ) * τ) ^ 2 := by positivity
  have h₂ := mul_le_mul_of_nonneg_left (hb.uv i) h₁
  have h₃ := mul_le_mul_of_nonneg_left ha.charge hb.npos.le
  have h₄ := sq_nonneg (2 * 1.571 * |e.v i| - ((n : ℝ) * τ) * e.u i)
  have h₅ := sq_abs (e.v i)
  have h₆ := congrArg (fun x => (2 * 1.571 : ℝ) ^ 2 * x) h₅
  have h₇ := congrArg (fun x => ((n : ℝ) * τ) ^ 2 * x) h₅
  apply le_of_sq_le_sq _ (by linarith only [hk])
  linarith only [hb.entropy, hb.order, hk', h₂, h₃, h₄, h₆, h₇]

theorem peak (h : EdgeData e f) (hb : EdgeBudget e U) (ha : SmallAngle n U τ)
    {i : Fin n} (hh : |f.h i| ≤ τ) : |f.q i| ≤ 5.36 * kappa n := by
  have h₁ := h.profile hb ha hh
  rw [e.prod_eq] at h₁
  linarith only [h₁, cross hb ha i, hb.uv i, hb.entropy, kappa_one hb.order, sq_nonneg (e.v i)]

theorem bounds {a : State} (h : EdgeData e f) (hb : EdgeBudget e U) (ha : SmallAngle n U τ)
    (hh : ∀ i, |f.h i| ≤ τ) (hf : FieldData a f) (hs : Spectral a) :
    a.Q ≤ 2.05 ∧ ∀ i, |f.q i| + 1.415 * a.P ≤ 8.3 * kappa a.n := by
  have hQ := (h.radial hb ha hh).lower hs.radial₀ hf.radial.ge
  have hP : a.P ≤ 2.05 := by
    apply le_of_sq_le_sq _ (by norm_num)
    linarith only [hs.spectral, hs.value₀, pow_le_pow_left₀ hs.radial₀ hQ 2]
  refine ⟨hQ, fun i => ?_⟩
  rw [hf.order]
  linarith only [hP, h.peak hb ha (hh i), kappa_one hb.order]

end EdgeData

end Erdos1045.Frozen
