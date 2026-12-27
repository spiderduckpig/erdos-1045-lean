module

public import Diameter.Saturation
public import Diameter.SaturationKKT
public import Diameter.Base
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.Complex.RealDeriv
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ}

theorem Optimal.diameter_cut (hz : Optimal z)
    (s : Set (Fin n)) (hs : s.Nonempty) (ht : sᶜ.Nonempty) :
    ∃ i ∈ s, ∃ j ∉ s, ‖z i - z j‖ = 2 :=
  Erdos1045.diameter_cut hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) s hs ht

theorem Optimal.diameter_partner (hz : Optimal z) (hn : 2 ≤ n) (i : Fin n) :
    ∃ j, ‖z i - z j‖ = 2 :=
  Erdos1045.diameter_partner hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) i

namespace Saturation

theorem log_norm_deriv {f : ℝ → ℂ} {x : ℝ} {d : ℂ}
    (h : HasDerivAt f d x) (hn : f x ≠ 0) :
    HasDerivAt (fun t => Real.log ‖f t‖) (d / f x).re x := by
  have hh := (h.norm_sq.log (pow_ne_zero 2 (norm_ne_zero_iff.mpr hn))).div_const 2
  have he : (fun t => Real.log (‖f t‖ ^ 2) / 2) = fun t => Real.log ‖f t‖ := by
    funext t
    rw [Real.log_pow]
    norm_num
  rw [he] at hh
  convert hh using 1
  rw [Complex.inner, Complex.div_re, Complex.normSq_eq_norm_sq, Complex.mul_re, Complex.conj_re,
    Complex.conj_im]
  ring

theorem decrease_right {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0) (hn : d < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), f t < f 0 := by
  filter_upwards [hd.tendsto_slope_zero_right.eventually (gt_mem_nhds hn),
    self_mem_nhdsWithin] with t h ht
  change 0 < t at ht
  change t⁻¹ * (f (0 + t) - f 0) < 0 at h
  rw [zero_add] at h
  exact sub_neg.mp (neg_of_mul_neg_right h (inv_nonneg.mpr ht.le))

theorem deriv_nonpos {f : ℝ → ℝ} {d : ℝ} (hd : HasDerivAt f d 0)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), f t ≤ f 0) : d ≤ 0 := by
  by_contra! hd'
  obtain ⟨t, ht, he⟩ := (h.and (decrease_right hd.neg (neg_neg_of_pos hd'))).exists
  exact he.not_ge (neg_le_neg ht)

/-- Logarithmic derivative of one directed pair. The diagonal convention is zero. -/
def rate (z v : Fin n → ℂ) (i j : Fin n) : ℝ :=
  ((v i - v j) / (z i - z j)).re

@[simp] theorem rate_self (z v : Fin n → ℂ) (i : Fin n) : rate z v i i = 0 := by
  simp [rate]

theorem rate_comm (z v : Fin n → ℂ) (i j : Fin n) : rate z v i j = rate z v j i := by
  unfold rate
  rw [← neg_sub (v j) (v i), ← neg_sub (z j) (z i), neg_div_neg_eq]

theorem rate_dilation (hi : Function.Injective z) (i j : Fin n) (hij : i ≠ j) :
    rate z z i j = 1 := by
  simp [rate, div_self (sub_ne_zero.mpr (hi.ne hij))]

def rates (z : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℝ] (Fin n × Fin n → ℝ) where
  toFun v e := rate z v e.1 e.2
  map_add' v w := by
    funext e
    simp only [Pi.add_apply, rate, add_sub_add_comm, add_div, Complex.add_re]
  map_smul' c v := by
    funext e
    simp only [rate, Pi.smul_apply, RingHom.id_apply, Complex.real_smul, smul_eq_mul]
    rw [← mul_sub, mul_div_assoc]
    simp

def totalRate (z : Fin n → ℂ) : (Fin n → ℂ) →ₗ[ℝ] ℝ where
  toFun v := ∑ i, ∑ j, rates z v (i, j)
  map_add' v w := by simp only [map_add, Pi.add_apply, sum_add_distrib]
  map_smul' c v := by simp only [map_smul, Pi.smul_apply, RingHom.id_apply, smul_sum]

theorem totalRate_erase (z v : Fin n → ℂ) :
    totalRate z v = ∑ i, ∑ j ∈ univ.erase i, rate z v i j := by
  change (∑ i, ∑ j, rate z v i j) = _
  exact sum_congr rfl fun i _ => (sum_erase univ (rate_self z v i)).symm

theorem totalRate_dilation (hi : Function.Injective z) :
    totalRate z z = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
  rw [totalRate_erase]
  have he (i : Fin n) : (∑ j ∈ univ.erase i, rate z z i j) = ((n - 1 : ℕ) : ℝ) := by
    rw [sum_congr rfl (g := fun _ => (1 : ℝ))
      (fun j hj => rate_dilation hi i j (mem_erase.mp hj).1.symm)]
    simp
  simp [he]

theorem log_product (hi : Function.Injective z) :
    Real.log (Δ z) = ∑ i, ∑ j ∈ univ.erase i, Real.log ‖z i - z j‖ := by
  have hn (i : Fin n) : ∀ j ∈ univ.erase i, ‖z i - z j‖ ≠ 0 :=
    fun _ h => norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hi.ne (mem_erase.mp h).1.symm))
  rw [Δ, Real.log_prod (fun i _ => prod_ne_zero_iff.mpr (hn i))]
  exact sum_congr rfl fun i _ => Real.log_prod (hn i)

theorem log_deriv {w : ℝ → Fin n → ℂ} {v : Fin n → ℂ} {x : ℝ}
    (hd : ∀ i, HasDerivAt (fun t => w t i) (v i) x) (hi : Function.Injective (w x)) :
    HasDerivAt (fun t => Real.log (Δ (w t))) (totalRate (w x) v) x := by
  have hc : ContinuousAt w x := continuousAt_pi.mpr fun i => (hd i).continuousAt
  have hp : ∀ᶠ t in 𝓝 x, 0 < Δ (w t) :=
    ((continuous_Δ n).continuousAt.comp hc).eventually (lt_mem_nhds (Δ_pos_iff.mpr hi))
  rw [totalRate_erase]
  refine HasDerivAt.congr_of_eventuallyEq (f := fun t => ∑ i, ∑ j ∈ univ.erase i,
    Real.log ‖w t i - w t j‖) ?_ (hp.mono fun _ h => log_product (Δ_pos_iff.mp h))
  refine HasDerivAt.fun_sum fun i _ => HasDerivAt.fun_sum fun j hj => ?_
  exact log_norm_deriv ((hd i).sub (hd j)) (sub_ne_zero.mpr (hi.ne (mem_erase.mp hj).1.symm))

/-- A strictly inward initial velocity gives a one-sided feasible motion. -/
theorem feasible_right {w : ℝ → Fin n → ℂ} {v : Fin n → ℂ}
    (hf : Feasible (w 0)) (hd : ∀ i, HasDerivAt (fun t => w t i) (v i) 0)
    (ha : ∀ i j, ‖w 0 i - w 0 j‖ = 2 → rate (w 0) v i j < 0) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Feasible (w t) := by
  have hc : ContinuousAt w 0 := continuousAt_pi.mpr fun i => (hd i).continuousAt
  refine eventually_feasible_of_active hf (hc.tendsto.mono_left nhdsWithin_le_nhds) ?_
  intro i j he
  have hn : w 0 i - w 0 j ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ two_ne_zero)
  have hh := log_norm_deriv ((hd i).sub (hd j)) hn
  filter_upwards [decrease_right hh (ha i j he)] with t ht
  change Real.log ‖w t i - w t j‖ < Real.log ‖w 0 i - w 0 j‖ at ht
  rw [he] at ht
  by_contra! h
  exact ht.not_ge (Real.log_le_log zero_lt_two h.le)

/-- At a local maximum no strictly inward velocity increases the product to first order. -/
theorem first_variation (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    (v : Fin n → ℂ) (ha : ∀ i j, ‖z i - z j‖ = 2 → rate z v i j < 0) :
    totalRate z v ≤ 0 := by
  let w : ℝ → Fin n → ℂ := fun t i => z i + t * v i
  have h0 : w 0 = z := by funext; simp [w]
  have hd (i : Fin n) : HasDerivAt (fun t => w t i) (v i) 0 := by
    simpa [w] using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (v i)).const_add (z i))
  have hc : ContinuousAt w 0 := continuousAt_pi.mpr fun i => (hd i).continuousAt
  have ht : Tendsto w (𝓝[>] (0 : ℝ)) (𝓝 z) := by
    rw [← h0]
    exact hc.tendsto.mono_left nhdsWithin_le_nhds
  have hw := feasible_right (by rwa [h0]) hd (by rwa [h0])
  have hlog := log_deriv hd (by rw [h0]; exact Δ_pos_iff.mp hpos)
  rw [h0] at hlog
  apply deriv_nonpos hlog
  filter_upwards [hw, ht.eventually hmax,
    ht.eventually ((continuous_Δ n).continuousAt.eventually (lt_mem_nhds hpos))]
    with t ht' hm hp
  rw [h0]
  exact Real.log_le_log hp (hm ht')

end Saturation

end Erdos1045
