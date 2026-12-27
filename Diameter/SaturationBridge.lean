module

public import Diameter.SaturationBoundary
public import Diameter.SaturationWeights
public import Diameter.GraphTree

@[expose] public section

noncomputable section

open Filter Topology Metric Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

namespace Saturation

/-- The local hypothesis restricted to a disk tangent to the origin suffices. -/
theorem tangent_disk {p : ℂ → Prop}
    (hp : ∀ᶠ t in 𝓝[{t : ℂ | ‖1 - t‖ ≤ 1}] 0, p t) :
    ∃ r : ℝ, 0 < r ∧ ∀ t ∈ ball (r : ℂ) r, p t := by
  obtain ⟨δ, hδ, h⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hp)
  let r := min (δ / 2) 1
  have hr : 0 < r := lt_min (by positivity) zero_lt_one
  have hl : r ≤ δ / 2 := min_le_left _ _
  have hu : r ≤ 1 := min_le_right _ _
  refine ⟨r, hr, fun t ht => h ?_ ?_⟩
  · have hd := dist_triangle t (r : ℂ) 0
    rw [dist_zero_right (r : ℂ), Complex.norm_of_nonneg hr.le] at hd
    linarith [mem_ball.mp ht]
  · change ‖1 - t‖ ≤ 1
    rw [← dist_eq_norm]
    have hd := dist_triangle (1 : ℂ) (r : ℂ) t
    rw [dist_eq_norm (1 : ℂ) (r : ℂ), ← Complex.ofReal_one, ← Complex.ofReal_sub,
      Complex.norm_of_nonneg (sub_nonneg.mpr hu), Complex.ofReal_one, dist_comm (r : ℂ) t] at hd
    linarith [mem_ball.mp ht]

/-- A direction preserving or shortening every contact on a tangent disk,
which produces a collision at parameter one, strictly decreases log product. -/
theorem strict_disk_variation (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    (v : Fin n → ℂ)
    (ha : ∀ i j, ‖z i - z j‖ = 2 → v i = v j ∨ v i - v j = z j - z i)
    (hcol : ∃ i j, i ≠ j ∧ v i - v j = z j - z i) :
    totalRate z v < 0 := by
  let w := fun (t : ℂ) i => z i + t * v i
  let f := fun t => vand (w t)
  have h0 : w 0 = z := by funext; simp [w]
  have hw (i : Fin n) : Differentiable ℂ (fun t => w t i) := by unfold w; fun_prop
  have hd : Differentiable ℂ f := differentiable_vand hw
  have hs : f 0 ≠ 0 := by
    apply norm_pos_iff.mp
    simpa only [f, norm_vand, h0] using hpos
  have h1 : f 1 = 0 := by
    obtain ⟨i, j, hij, he⟩ := hcol
    apply vand_eq_zero (z := w 1) hij
    simp only [w, one_mul]
    rw [sub_eq_iff_eq_add.mp he]
    ring
  let C := {t : ℂ | ‖1 - t‖ ≤ 1}
  have ht : Tendsto w (𝓝[C] 0) (𝓝 z) := by
    rw [← h0]
    exact (continuous_pi fun i => (hw i).continuous).continuousAt.continuousWithinAt
  have hfeas : ∀ᶠ t in 𝓝[C] 0, Feasible (w t) := by
    refine eventually_feasible_of_active hf ht ?_
    intro i j hij
    filter_upwards [self_mem_nhdsWithin] with t ht'
    change ‖1 - t‖ ≤ 1 at ht'
    simp only [w, add_sub_add_comm, ← mul_sub]
    rcases ha i j hij with he | he
    · simp [he, hij]
    · rw [he, ← neg_sub (z i) (z j), mul_neg, ← sub_eq_add_neg,
        ← one_sub_mul, norm_mul, hij]
      exact mul_le_of_le_one_left zero_le_two ht'
  have hbound : ∀ᶠ t in 𝓝[C] 0, ‖f t‖ ≤ ‖f 0‖ := by
    filter_upwards [hfeas, ht.eventually hmax] with t he hm
    simpa only [f, norm_vand, h0] using hm he
  obtain ⟨r, hr, hb⟩ := tangent_disk hbound
  have hv (i : Fin n) : HasDerivAt (fun t : ℝ => w t i) (v i) 0 := by
    simpa [w] using (((hasDerivAt_id' (0 : ℝ)).ofReal_comp.mul_const (v i)).const_add (z i))
  have hlog := log_deriv (w := fun t : ℝ => w t) hv (by
    rw [Complex.ofReal_zero, h0]
    exact Δ_pos_iff.mp hpos)
  apply tangent_log_deriv_neg hd hs h1 hr hb
  simpa only [f, norm_vand, Complex.ofReal_zero, h0] using hlog

end Saturation

/-- A bridge carries a strictly positive multiplier at a positive local maximum. -/
theorem Equilibrium.bridge_pos (h : Equilibrium z μ) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    {a b : Fin n} (hab : (diameterGraph z).Adj a b)
    (hb : (diameterGraph z).IsBridge s(a,b)) :
    0 < μ a b := by
  classical
  obtain ⟨s, ha, hb', hc⟩ := bridge_cut hb hab
  let v := fun i => if i ∈ s then z b - z a else 0
  have ha' (i j : Fin n) (he : ‖z i - z j‖ = 2) :
      v i = v j ∨ v i - v j = z j - z i := by
    by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
    · exact Or.inl (by simp [v, hi, hj])
    · obtain ⟨rfl, rfl⟩ := hc i hi j hj he
      exact Or.inr (by simp [v, hi, hj])
    · obtain ⟨rfl, rfl⟩ := hc j hj i hi ((norm_sub_rev _ _).trans he)
      exact Or.inr (by simp [v, hi, hj])
    · exact Or.inl (by simp [v, hi, hj])
  have hn := Saturation.strict_disk_variation hf hpos hmax v ha'
    ⟨a, b, hab.ne, by simp [v, ha, hb']⟩
  by_contra! hn'
  have hz := le_antisymm hn' (h.nonneg a b)
  have hm (i j : Fin n) (hi : i ∈ s) (hj : j ∉ s) : μ i j = 0 := by
    by_cases he : ‖z i - z j‖ = 2
    · obtain ⟨rfl, rfl⟩ := hc i hi j hj he
      exact hz
    · exact h.support i j he
  rw [h.rate_eq] at hn
  apply hn.ne
  refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
  by_cases hi : i ∈ s <;> by_cases hj : j ∈ s
  · simp [Saturation.rate, v, hi, hj]
  · rw [hm i j hi hj, zero_mul]
  · rw [h.symm, hm j i hj hi, zero_mul]
  · simp [Saturation.rate, v, hi, hj]

theorem Optimal.bridge_pos (hz : Optimal z) (h : Equilibrium z μ)
    {a b : Fin n} (hab : (diameterGraph z).Adj a b)
    (hb : (diameterGraph z).IsBridge s(a,b)) :
    0 < μ a b :=
  h.bridge_pos hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal) hab hb

end Erdos1045
