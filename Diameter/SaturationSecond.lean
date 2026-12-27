module

public import Diameter.SaturationVariation
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Analysis.Calculus.Deriv.Pow
import Diameter.BuildAfterSaturationBridge

@[expose] public section

noncomputable section

open Filter Topology Finset Metric

namespace Erdos1045.Saturation

variable {n : ℕ} {z : Fin n → ℂ}

/-- A one-sided second derivative test which includes the case of strictly
negative first derivative. -/
theorem decrease_second {f g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (hg : HasDerivAt g d 0)
    (h0 : g 0 ≤ 0) (hd : d < 0) : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  have he := h.and (eventually_nhdsWithin_iff.mp (decrease_right hg hd))
  obtain ⟨δ, hδ, hδ'⟩ := Metric.eventually_nhds_iff.mp he
  filter_upwards [Ioo_mem_nhdsGT hδ] with t ht
  have hh (x : ℝ) (hx : x ∈ Set.Icc 0 t) : dist x 0 < δ := by
    rw [dist_zero_right, Real.norm_of_nonneg hx.1]
    exact hx.2.trans_lt ht.2
  obtain ⟨c, hc, heq⟩ := exists_hasDerivAt_eq_slope f g ht.1
    (fun x hx => (hδ' (hh x hx)).1.continuousAt.continuousWithinAt)
    (fun x hx => (hδ' (hh x (Set.Ioo_subset_Icc_self hx))).1)
  have hn := ((hδ' (hh c (Set.Ioo_subset_Icc_self hc))).2 hc.1).trans_le h0
  rw [heq, sub_zero] at hn
  have hx := (div_lt_iff₀ ht.1).mp hn
  rw [zero_mul] at hx
  exact sub_neg.mp hx

theorem second_deriv_nonpos {f g : ℝ → ℝ} {d : ℝ}
    (h : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t) (hg : HasDerivAt g d 0)
    (h0 : g 0 = 0) (hm : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : d ≤ 0 := by
  by_contra! hd
  have hh := decrease_second (f := -f) (g := -g) (h.mono fun _ e => e.neg) hg.neg
    (by simp [h0]) (neg_neg_of_pos hd)
  obtain ⟨t, ht, he⟩ := (hh.and hm).exists
  exact ht.not_ge (neg_le_neg he)

/-- The real part of the square of a relative complex velocity. -/
def bend (z v : Fin n → ℂ) (i j : Fin n) : ℝ :=
  (((v i - v j) / (z i - z j)) ^ 2).re

theorem bend_comm (z v : Fin n → ℂ) (i j : Fin n) : bend z v i j = bend z v j i := by
  unfold bend
  rw [← neg_sub (v j) (v i), ← neg_sub (z j) (z i), neg_div_neg_eq]

theorem bend_neg (z v : Fin n → ℂ) (i j : Fin n) : bend z (-v) i j = bend z v i j := by
  simp only [bend, Pi.neg_apply, neg_sub_neg]
  rw [← neg_sub (v i) (v j), neg_div, neg_sq]

def curve (z v a : Fin n → ℂ) (t : ℂ) (i : Fin n) : ℂ :=
  z i + t * v i + t ^ 2 * (a i / 2)

def speed (v a : Fin n → ℂ) (t : ℂ) (i : Fin n) : ℂ :=
  v i + t * a i

@[simp] theorem curve_zero (z v a : Fin n → ℂ) : curve z v a 0 = z := by
  funext; simp [curve]

@[simp] theorem speed_zero (v a : Fin n → ℂ) : speed v a 0 = v := by
  funext; simp [speed]

theorem curve_deriv (z v a : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    HasDerivAt (fun x => curve z v a x i) (speed v a t i) t := by
  have hd := (hasDerivAt_id' t)
  have h := ((hd.mul_const (v i)).const_add (z i)).add ((hd.pow 2).mul_const (a i / 2))
  convert h using 1
  · funext; simp [curve]
  · simp [speed]
    ring

theorem speed_deriv (v a : Fin n → ℂ) (i : Fin n) (t : ℂ) :
    HasDerivAt (fun x => speed v a x i) (a i) t := by
  simpa [speed] using (((hasDerivAt_id' t).mul_const (a i)).const_add (v i))

theorem curve_rate_deriv (hi : Function.Injective z) (v a : Fin n → ℂ) (i j : Fin n) :
    HasDerivAt (fun t : ℝ => rate (curve z v a t) (speed v a t) i j)
      (rate z a i j - bend z v i j) 0 := by
  by_cases hij : i = j
  · subst j
    simp [bend, hasDerivAt_const]
  have hn : curve z v a ((0 : ℝ) : ℂ) i - curve z v a ((0 : ℝ) : ℂ) j ≠ 0 := by
    simpa using sub_ne_zero.mpr (hi.ne hij)
  have hd := ((speed_deriv v a i _).sub (speed_deriv v a j _)).fun_div
    ((curve_deriv z v a i _).sub (curve_deriv z v a j _)) hn
  have hx := hd.real_of_complex
  simp only [Complex.ofReal_zero, curve_zero, speed_zero, Pi.sub_apply] at hx
  have he : ((a i - a j) * (z i - z j) - (v i - v j) * (v i - v j)) / (z i - z j) ^ 2 =
      (a i - a j) / (z i - z j) - ((v i - v j) / (z i - z j)) ^ 2 := by
    have h := sub_ne_zero.mpr (hi.ne hij)
    field_simp
  rw [he, Complex.sub_re] at hx
  exact hx

theorem curve_total_deriv (hi : Function.Injective z) (v a : Fin n → ℂ) :
    HasDerivAt (fun t : ℝ => totalRate (curve z v a t) (speed v a t))
      (totalRate z a - ∑ i, ∑ j, bend z v i j) 0 := by
  have h := HasDerivAt.fun_sum (u := univ) fun i _ =>
    HasDerivAt.fun_sum (u := univ) fun j _ => curve_rate_deriv hi v a i j
  simp only [sum_sub_distrib] at h
  exact h

theorem curve_injective (hi : Function.Injective z) (v a : Fin n → ℂ) :
    ∀ᶠ t : ℝ in 𝓝 0, Function.Injective (curve z v a t) := by
  have hc : ContinuousAt (fun t : ℝ => curve z v a t) 0 :=
    continuousAt_pi.mpr fun i => (curve_deriv z v a i _).comp_ofReal.continuousAt
  have hp : 0 < Δ (curve z v a ((0 : ℝ) : ℂ)) := by simpa using Δ_pos_iff.mpr hi
  exact (((continuous_Δ n).continuousAt.comp hc).eventually
    (lt_mem_nhds hp)).mono fun _ h => Δ_pos_iff.mp h

theorem curve_feasible (hf : Feasible z) (hi : Function.Injective z) (v a : Fin n → ℂ)
    (h₁ : ∀ i j, ‖z i - z j‖ = 2 → rate z v i j ≤ 0)
    (h₂ : ∀ i j, ‖z i - z j‖ = 2 → rate z a i j < bend z v i j) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, Feasible (curve z v a t) := by
  have hc : ContinuousAt (fun t : ℝ => curve z v a t) 0 :=
    continuousAt_pi.mpr fun i => (curve_deriv z v a i _).comp_ofReal.continuousAt
  have ht : Tendsto (fun t : ℝ => curve z v a t) (𝓝[>] 0) (𝓝 z) := by
    simpa only [Complex.ofReal_zero, curve_zero] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  refine eventually_feasible_of_active hf ht ?_
  intro i j hij
  have hne : i ≠ j := by rintro rfl; simp at hij
  let f := fun t : ℝ => Real.log ‖curve z v a t i - curve z v a t j‖
  let g := fun t : ℝ => rate (curve z v a t) (speed v a t) i j
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t := by
    filter_upwards [curve_injective hi v a] with t ht
    exact log_norm_deriv (((curve_deriv z v a i _).comp_ofReal).sub
      ((curve_deriv z v a j _).comp_ofReal)) (sub_ne_zero.mpr (ht.ne hne))
  have hn := decrease_second hh (curve_rate_deriv hi v a i j)
    (by simpa [g] using h₁ i j hij) (sub_neg.mpr (h₂ i j hij))
  filter_upwards [hn] with t hneg
  simp only [f, Complex.ofReal_zero, curve_zero, hij] at hneg
  by_contra! h
  exact hneg.not_ge (Real.log_le_log zero_lt_two h.le)

/-- A second-order necessary condition without introducing a smooth chart:
use any acceleration which strictly shortens the remaining active distances. -/
theorem second_variation (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) (v a : Fin n → ℂ)
    (h₁ : ∀ i j, ‖z i - z j‖ = 2 → rate z v i j ≤ 0)
    (h₂ : ∀ i j, ‖z i - z j‖ = 2 → rate z a i j < bend z v i j)
    (hv : totalRate z v = 0) :
    totalRate z a ≤ ∑ i, ∑ j, bend z v i j := by
  have hi := Δ_pos_iff.mp hpos
  let f := fun t : ℝ => Real.log (Δ (curve z v a t))
  let g := fun t : ℝ => totalRate (curve z v a t) (speed v a t)
  have hh : ∀ᶠ t in 𝓝 (0 : ℝ), HasDerivAt f (g t) t := by
    filter_upwards [curve_injective hi v a] with t ht
    exact log_deriv (w := fun x : ℝ => curve z v a x)
      (fun i => (curve_deriv z v a i _).comp_ofReal) ht
  have hc : ContinuousAt (fun t : ℝ => curve z v a t) 0 :=
    continuousAt_pi.mpr fun i => (curve_deriv z v a i _).comp_ofReal.continuousAt
  have ht : Tendsto (fun t : ℝ => curve z v a t) (𝓝[>] 0) (𝓝 z) := by
    simpa only [Complex.ofReal_zero, curve_zero] using hc.tendsto.mono_left
      (nhdsWithin_le_nhds (s := Set.Ioi 0))
  apply sub_nonpos.mp
  apply second_deriv_nonpos hh (curve_total_deriv hi v a) (by simp [g, hv])
  filter_upwards [curve_feasible hf hi v a h₁ h₂, ht.eventually hmax,
    (curve_injective hi v a).filter_mono nhdsWithin_le_nhds] with t he hm hi'
  simp only [f, Complex.ofReal_zero, curve_zero]
  exact Real.log_le_log (Δ_pos_iff.mpr hi') (hm he)

end Erdos1045.Saturation
