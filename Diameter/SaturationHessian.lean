module

public import Diameter.SaturationRates
public import Diameter.SaturationSecond

@[expose] public section

noncomputable section

open Filter Topology Finset

namespace Erdos1045

variable {n : ℕ} {z : Fin n → ℂ} {μ ν : Fin n → Fin n → ℝ}

open Saturation

theorem Equilibrium.prescribed (h : Equilibrium z μ) {v : Fin n → ℂ}
    {r : Fin n → Fin n → ℝ} (hv : ∀ i j, ‖z i - z j‖ = 2 → rate z v i j = r i j) :
    totalRate z v = ∑ i, ∑ j, μ i j * r i j := by
  rw [h.rate_eq]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases he : ‖z i - z j‖ = 2
  · rw [hv i j he]
  · rw [h.support _ _ he, zero_mul, zero_mul]

theorem Equilibrium.unique_of_ratesOnto (h : Equilibrium z μ) (h' : Equilibrium z ν)
    (hr : RatesOnto z) : μ = ν := by
  obtain ⟨v, hv⟩ := hr (fun i j => μ i j - ν i j)
    (fun i j => by rw [h.symm i j, h'.symm i j])
  have he : (∑ i, ∑ j, (μ i j - ν i j) ^ 2) = 0 := by
    have hh := (h.prescribed hv).symm.trans (h'.prescribed hv)
    simp only [sq, sub_mul, sum_sub_distrib, hh, sub_self]
  funext i j
  have h0 := (sum_eq_zero_iff_of_nonneg
    (fun i _ => sum_nonneg fun j _ => sq_nonneg (μ i j - ν i j))).mp he i (mem_univ _)
  have hp := (sum_eq_zero_iff_of_nonneg
    (fun j _ => sq_nonneg (μ i j - ν i j))).mp h0 j (mem_univ _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp hp)

namespace Saturation

/-- The log-product Lagrangian Hessian in a velocity direction, on ordered pairs. -/
def curvature (z : Fin n → ℂ) (μ : Fin n → Fin n → ℝ) (v : Fin n → ℂ) : ℝ :=
  ∑ i, ∑ j, (μ i j - 1) * bend z v i j

theorem curvature_neg (z : Fin n → ℂ) (μ : Fin n → Fin n → ℝ) (v : Fin n → ℂ) :
    curvature z μ (-v) = curvature z μ v := by
  simp only [curvature, bend_neg]

theorem rate_neg (z v : Fin n → ℂ) (i j : Fin n) : rate z (-v) i j = -rate z v i j := by
  simp only [rate, Pi.neg_apply, neg_sub_neg]
  rw [← neg_sub (v i) (v j), neg_div, Complex.neg_re]

theorem curvature_nonpos (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    (h : Equilibrium z μ) (hr : RatesOnto z) (v : Fin n → ℂ)
    (hin : ∀ i j, ‖z i - z j‖ = 2 → rate z v i j ≤ 0)
    (hcrit : ∀ i j, μ i j ≠ 0 → rate z v i j = 0) :
    curvature z μ v ≤ 0 := by
  have hv : totalRate z v = 0 := by
    rw [h.rate_eq]
    refine sum_eq_zero fun i _ => sum_eq_zero fun j _ => ?_
    by_cases he : μ i j = 0
    · rw [he, zero_mul]
    · rw [hcrit i j he, mul_zero]
  have he (ε : ℝ) (hε : 0 < ε) :
      curvature z μ v ≤ ε * ∑ i, ∑ j, μ i j := by
    obtain ⟨a, ha⟩ := hr (fun i j => bend z v i j - ε)
      (fun i j => by rw [bend_comm z v i j])
    have h₂ (i j : Fin n) (he : ‖z i - z j‖ = 2) : rate z a i j < bend z v i j := by
      rw [ha _ _ he]
      exact sub_lt_self _ hε
    have hh := second_variation hf hpos hmax v a hin h₂ hv
    rw [h.prescribed ha] at hh
    simp only [mul_sub, sum_sub_distrib, ← sum_mul] at hh
    simp only [curvature, sub_mul, one_mul, sum_sub_distrib]
    rw [mul_comm ε]
    linarith
  by_contra! hp
  let m := ∑ i, ∑ j, μ i j
  have hm : 0 ≤ m := sum_nonneg fun i _ => sum_nonneg fun j _ => h.nonneg i j
  let ε := curvature z μ v / (m + 1)
  have hε : 0 < ε := div_pos hp (by positivity)
  have hh : curvature z μ v ≤ ε * m := he ε hε
  have heq : ε * (m + 1) = curvature z μ v := div_mul_cancel₀ _ (by positivity)
  linarith

/-- A single zero-weight constraint can be shortened by choosing the sign of
the entire velocity. A zero directional derivative is also admissible. -/
theorem curvature_nonpos_except (hf : Feasible z) (hpos : 0 < Δ z)
    (hmax : ∀ᶠ w in 𝓝 z, Feasible w → Δ w ≤ Δ z)
    (h : Equilibrium z μ) (hr : RatesOnto z) (v : Fin n → ℂ)
    {a b : Fin n} (hz : μ a b = 0)
    (hv : ∀ i j, ‖z i - z j‖ = 2 → s(i,j) ≠ s(a,b) → rate z v i j = 0) :
    curvature z μ v ≤ 0 := by
  have hcrit (i j : Fin n) (he : μ i j ≠ 0) : rate z v i j = 0 := by
    apply hv i j (of_not_not fun hn => he (h.support i j hn))
    intro hij
    rcases Sym2.eq_iff.mp hij with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact he hz
    · exact he ((h.symm i j).trans hz)
  rcases le_total (rate z v a b) 0 with hn | hn
  · refine curvature_nonpos hf hpos hmax h hr v ?_ hcrit
    intro i j he
    by_cases hs : s(i,j) = s(a,b)
    · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact hn
      · rw [rate_comm]; exact hn
    exact (hv i j he hs).le
  · rw [← curvature_neg]
    refine curvature_nonpos hf hpos hmax h hr (-v) ?_ ?_
    · intro i j he
      rw [rate_neg, neg_nonpos]
      by_cases hs : s(i,j) = s(a,b)
      · rcases Sym2.eq_iff.mp hs with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact hn
        · rw [rate_comm]; exact hn
      exact (hv i j he hs).ge
    · intro i j he
      rw [rate_neg, hcrit i j he, neg_zero]

end Saturation

end Erdos1045
