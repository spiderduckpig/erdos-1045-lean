module

public import Diameter.SaturationVariation
public import Mathlib.Basic.Complex.BigOperators

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ}

/-- Multipliers for the logarithmic distance constraints. The normalization is
independent of the diameter. A diagonal summand is always zero. -/
structure Equilibrium (z : Fin n → ℂ) (μ : Fin n → Fin n → ℝ) : Prop where
  symm : ∀ i j, μ i j = μ j i
  nonneg : ∀ i j, 0 ≤ μ i j
  support : ∀ i j, ‖z i - z j‖ ≠ 2 → μ i j = 0
  balance : ∀ i, ∑ j, ((1 - μ i j : ℝ) : ℂ) / (z i - z j) = 0

namespace Saturation

theorem weighted_rate (z v : Fin n → ℂ) (b : Fin n → Fin n → ℝ)
    (hb : ∀ i j, b i j = b j i) :
    (∑ i, ∑ j, b i j * rate z v i j) =
      2 * (∑ i, v i * ∑ j, (b i j : ℂ) / (z i - z j)).re := by
  let g (i j : Fin n) := (v i * ((b i j : ℂ) / (z i - z j))).re
  have he (i j : Fin n) : b i j * rate z v i j = g i j + g j i := by
    unfold g rate
    rw [hb j i, ← neg_sub (z i) (z j), div_neg, mul_neg, Complex.neg_re,
      ← sub_eq_add_neg, ← Complex.sub_re, ← sub_mul]
    have h : (v i - v j) * ((b i j : ℂ) / (z i - z j)) =
        (b i j : ℂ) * ((v i - v j) / (z i - z j)) := by ring
    rw [h]
    simp
  have hg : (∑ i, v i * ∑ j, (b i j : ℂ) / (z i - z j)).re = ∑ i, ∑ j, g i j := by
    simp only [mul_sum, Complex.re_sum, g]
  rw [hg]
  simp_rw [he, sum_add_distrib]
  rw [sum_comm (f := fun i j => g j i), two_mul]

theorem equilibrium_of_rate (μ : Fin n → Fin n → ℝ)
    (hs : ∀ i j, μ i j = μ j i) (hn : ∀ i j, 0 ≤ μ i j)
    (ha : ∀ i j, ‖z i - z j‖ ≠ 2 → μ i j = 0)
    (hv : ∀ v, totalRate z v = ∑ i, ∑ j, μ i j * rate z v i j) :
    Equilibrium z μ := by
  refine ⟨hs, hn, ha, ?_⟩
  let b := fun i j => 1 - μ i j
  have hb (i j : Fin n) : b i j = b j i := by simp only [b, hs i j]
  have h (v : Fin n → ℂ) : (∑ i, ∑ j, b i j * rate z v i j) = 0 := by
    simp only [b, sub_mul, one_mul, sum_sub_distrib]
    exact sub_eq_zero.mpr (hv v)
  intro i
  let a := ∑ j, (b i j : ℂ) / (z i - z j)
  change a = 0
  by_contra hn'
  let v := fun j => if j = i then a⁻¹ else (0 : ℂ)
  have hv' := h v
  rw [weighted_rate _ _ b hb, sum_eq_single i] at hv'
  · change 2 * (v i * a).re = 0 at hv'
    simp [v, hn'] at hv'
  · intro j _ hj
    simp [v, hj]
  · simp

theorem symmetrize (m : Fin n × Fin n → ℝ) (z v : Fin n → ℂ) :
    (∑ e : Fin n × Fin n, m e * rates z v e) =
      ∑ i, ∑ j, (m (i, j) + m (j, i)) / 2 * rate z v i j := by
  rw [Fintype.sum_prod_type]
  let g := fun i j => m (i, j) * rate z v i j
  have he (i j : Fin n) : (m (i, j) + m (j, i)) / 2 * rate z v i j =
      (g i j + g j i) / 2 := by
    unfold g
    rw [rate_comm z v j i]
    ring
  simp_rw [he, ← sum_div, sum_add_distrib]
  rw [sum_comm (f := fun i j => g j i)]
  change (∑ i, ∑ j, g i j) = _
  ring

end Saturation

open Saturation

/-- Nonnegative symmetric first-order multipliers at any positive local maximum.
No independence of the active differentials is needed. -/
theorem exists_equilibrium (hn : 2 ≤ n) (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z) :
    ∃ μ, Equilibrium z μ := by
  have hi := Δ_pos_iff.mp hpos
  let s : Set (Fin n × Fin n) := {e | ‖z e.1 - z e.2‖ = 2}
  have hp : 0 < totalRate z z := by
    rw [totalRate_dilation hi]
    exact mul_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr (by omega))
  have ha : ∀ e ∈ s, 0 < rates z z e := by
    rintro ⟨i, j⟩ he
    change ‖z i - z j‖ = 2 at he
    change 0 < rate z z i j
    have hij : i ≠ j := by rintro rfl; simp at he
    rw [rate_dilation hi _ _ hij]
    exact zero_lt_one
  obtain ⟨m, hm, hs, hv⟩ := finite_multipliers (rates z) (totalRate z) s z hp ha
    (fun v h => first_variation hf hpos hmax v fun i j h' => h (i,j) h')
  refine ⟨_, equilibrium_of_rate (fun i j => (m (i,j) + m (j,i)) / 2) ?_ ?_ ?_ ?_⟩
  · exact fun i j => by rw [add_comm]
  · exact fun i j => div_nonneg (add_nonneg (hm _) (hm _)) zero_le_two
  · intro i j he
    have h' : ‖z j - z i‖ ≠ 2 := by rw [norm_sub_rev]; exact he
    simp only [hs (i,j) he, hs (j,i) h', add_zero, zero_div]
  · exact fun v => (hv v).trans (symmetrize m z v)

theorem Optimal.exists_equilibrium (hz : Optimal z) (hn : 2 ≤ n) :
    ∃ μ, Equilibrium z μ :=
  Erdos1045.exists_equilibrium hn hz.1 hz.Δ_pos (Eventually.of_forall fun _ => hz.maximal)

variable {μ : Fin n → Fin n → ℝ}

theorem Equilibrium.diag (h : Equilibrium z μ) (i : Fin n) : μ i i = 0 :=
  h.support i i (by simp)

theorem Equilibrium.rate_eq (h : Equilibrium z μ) (v : Fin n → ℂ) :
    totalRate z v = ∑ i, ∑ j, μ i j * rate z v i j := by
  have hb (i j : Fin n) : 1 - μ i j = 1 - μ j i := by rw [h.symm]
  have he := weighted_rate z v (fun i j => 1 - μ i j) hb
  simp only [h.balance, mul_zero, sum_const_zero, Complex.zero_re,
    sub_mul, one_mul, sum_sub_distrib] at he
  exact sub_eq_zero.mp he

/-- Sum of multipliers over directed pairs. -/
theorem Equilibrium.total (h : Equilibrium z μ) (hi : Function.Injective z) :
    (∑ i, ∑ j, μ i j) = (n : ℝ) * ((n - 1 : ℕ) : ℝ) := by
  rw [← totalRate_dilation hi, h.rate_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : i = j
  · subst j; simp [h.diag]
  · rw [rate_dilation hi _ _ he, mul_one]

end Erdos1045
