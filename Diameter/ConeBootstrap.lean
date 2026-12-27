module

public import Diameter.ConeEntropy
public import Mathlib.Tactic.GCongr
import Diameter.BuildAfterSecantPrices100

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real

variable {n D H U T Z μ : ℝ}

/-- Common scalar data before the two rounds of angular estimates. -/
structure Budget (n D H U T Z μ : ℝ) : Prop where
  order : 128 ≤ n
  nonneg : 0 ≤ D
  trivial : D ≤ n ^ 2
  edge : 0 ≤ H
  perimeter : H ≤ 1.235 + D
  entropy : 0 ≤ U
  inclusion : U ≤ T
  trial : 0.224 ≤ μ
  log_identity : μ + (n - 1) / n * D = Z - 2 * T

theorem Budget.ratio (h : Budget n D H U T Z μ) : 0.992 ≤ (n - 1) / n := by
  have hn := h.order
  exact (le_div_iff₀ (show 0 < n by linarith)).mpr (by linarith)

theorem Budget.prefix (h : Budget n D H U T Z μ)
    (hp : μ ≤ 1.235 * 0.64 - 0.66 * U - 0.052 * (D - D^2 / (2 * n^2))) :
    D < 11 ∧ U < 0.87 ∧ H < 12.25 := by
  have hn := h.order
  have hn' : 0 < 2 * n^2 := by
    have : 0 < n := by linarith
    positivity
  have hd := h.nonneg
  have hu := h.entropy
  have hμ := h.trial
  have hq : D^2 / (2 * n^2) ≤ D / 2 :=
    (div_le_iff₀ hn').mpr (by nlinarith only [mul_le_mul_of_nonneg_left h.trivial hd])
  have h22 : D ≤ 22 := by linarith
  have hs : (128 : ℝ)^2 ≤ n^2 := (sq_le_sq₀ (by norm_num) (by linarith)).mpr hn
  have hq' : D^2 / (2 * n^2) ≤ 0.001 * D := by
    apply (div_le_iff₀ hn').mpr
    nlinarith only [hd, mul_le_mul_of_nonneg_left hs hd, mul_le_mul_of_nonneg_left h22 hd]
  exact ⟨by linarith, by linarith, by linarith [h.perimeter]⟩

/-- Projection multiplier and the total transferred edge charge. -/
def coeff (U W : ℝ) : ℝ :=
  0.37 + 11.4 * U / 128 + √(3.52 * U / 128) + W / 64

/-- Nonlinear estimate before paying for the mean term. -/
def Trade (n D H U T Z W c c' : ℝ) : Prop :=
  Z - 2 * T + c * U + c' * (T - U) ≤ coeff U W * H + D ^ 2 / (2 * n ^ 2)

private theorem control_mean (h : Budget n D H U T Z μ) {d₀ : ℝ} (hd : D ≤ d₀) :
    D ^ 2 / (2 * n ^ 2) ≤ d₀ / (2 * 128 ^ 2) * D := by
  have hn := h.order
  have hn' : 0 < n := by linarith
  have hs : (128 : ℝ)^2 ≤ n^2 := (sq_le_sq₀ (by norm_num) hn'.le).mpr hn
  apply (div_le_iff₀ (by positivity : 0 < 2 * n ^ 2)).mpr
  have hD := h.nonneg
  nlinarith only [mul_le_mul_of_nonneg_right hd hD,
    mul_le_mul_of_nonneg_right hs (mul_nonneg (hD.trans hd) hD)]

theorem Budget.close_trade (h : Budget n D H U T Z μ) {d₀ W c c' L : ℝ}
    (hd : D ≤ d₀) (hc : 0 ≤ c) (hc' : 0 ≤ c') (hw : 0 ≤ W)
    (hl : coeff U W + d₀ / (2 * 128 ^ 2) ≤ L) (hl' : L ≤ 0.9)
    (ht : Trade n D H U T Z W c c') :
    D ≤ H ∧ Z - 2 * T + c * U + c' * (T - U) ≤ L * H := by
  unfold Trade at ht
  have hU := h.entropy
  have hD := h.nonneg
  have hL : 0 ≤ coeff U W := by unfold coeff; positivity
  have hh : D ≤ H := by
    by_contra! h'
    have h₁ := mul_le_mul_of_nonneg_left h'.le hL
    have h₂ := mul_le_mul_of_nonneg_right (hl.trans hl') hD
    have h₃ := mul_le_mul_of_nonneg_right h.ratio hD
    linarith only [h₁, h₂, h₃, control_mean h hd, ht, h.log_identity, h.trial, hD,
      mul_nonneg hc hU, mul_nonneg hc' (sub_nonneg.mpr h.inclusion)]
  have h₀ : 0 ≤ d₀ := hD.trans hd
  have h₁ := mul_le_mul_of_nonneg_left hh (show 0 ≤ d₀ / (2 * 128 ^ 2) by positivity)
  exact ⟨hh, by linarith only [ht, control_mean h hd, h₁, mul_le_mul_of_nonneg_right hl h.edge]⟩

private theorem coeff_upper {u W d₀ L : ℝ} (hu : U ≤ u)
    (hL : √(3.52 * u / 128) ≤ L - 0.37 - 11.4 * u / 128 - W / 64 - d₀ / (2 * 128 ^ 2)) :
    coeff U W + d₀ / (2 * 128 ^ 2) ≤ L := by
  unfold coeff
  linarith only [hu, hL, sqrt_le_sqrt (show 3.52 * U / 128 ≤ 3.52 * u / 128 by linarith)]

private theorem reduce (h : Budget n D H U T Z μ) {c c' L : ℝ}
    (hl : 0 ≤ L) (hh : Z - 2 * T + c * U + c' * (T - U) ≤ L * H) :
    (0.992 - L) * D + c * U + c' * (T - U) ≤ 1.235 * L - 0.224 := by
  linarith only [h.log_identity, h.trial, hh, mul_le_mul_of_nonneg_right h.ratio h.nonneg,
    mul_le_mul_of_nonneg_left h.perimeter hl]

/-- The outputs needed by the cut argument and the matched-coordinate estimates. -/
structure Localized (D H U T Z : ℝ) : Prop where
  trade : 0.506 * D + 0.59 * T + 1.38 * U < 0.375
  deficit : D < 0.75
  entropy : U < 0.20
  edge : H ≤ 1.985
  angular : Z ≤ 0.485 * H + 1.41 * T - 1.38 * U
  full : 3.1 * T + Z < 3.5

/-- The two stages can use the multiplier at the actual edge entropy.
No independent lower bound on the perimeter is required. -/
theorem Budget.localize (h : Budget n D H U T Z μ)
    (hp : μ ≤ 1.235 * 0.64 - 0.66 * U - 0.052 * (D - D^2 / (2 * n^2)))
    (hr : H ≤ 12.25 → U ≤ 0.87 → Trade n D H U T Z 3.675 1.88 0.01)
    (hf : H ≤ 3.8 → U ≤ 0.40 → Trade n D H U T Z 1.31 1.98 0.59) :
    Localized D H U T Z := by
  obtain ⟨hd, hu, hh⟩ := h.prefix hp
  have hU := h.entropy
  have hD := h.nonneg
  have hUT := h.inclusion
  have hHP := h.perimeter
  have hr' := hr hh.le hu.le
  have hr₁ := (h.close_trade hd.le (by norm_num) (by norm_num) (by norm_num)
    (L := 0.662) (coeff_upper hu.le (by rw [sqrt_le_iff]; norm_num)) (by norm_num) hr').2
  have hr₂ := reduce h (by norm_num) hr₁
  have hd₁ : D ≤ 2.5 := by linarith
  have hu₁ : U ≤ 0.40 := by linarith
  have hf' := hf (by linarith) hu₁
  have h₁ := (h.close_trade hd₁ (by norm_num) (by norm_num) (by norm_num)
    (L := 0.533) (coeff_upper hu₁ (by rw [sqrt_le_iff]; norm_num)) (by norm_num) hf').2
  have h₁' := reduce h (by norm_num) h₁
  have hd₂ : D ≤ 1 := by linarith
  have hu₂ : U ≤ 0.24 := by linarith
  have h₂ := (h.close_trade hd₂ (by norm_num) (by norm_num) (by norm_num)
    (L := 0.495) (coeff_upper hu₂ (by rw [sqrt_le_iff]; norm_num)) (by norm_num) hf').2
  have h₂' := reduce h (by norm_num) h₂
  have hd₃ : D ≤ 0.8 := by linarith
  have hu₃ : U < 0.20 := by linarith
  have h₃ := (h.close_trade hd₃ (by norm_num) (by norm_num) (by norm_num)
    (L := 0.485) (coeff_upper hu₃.le (by rw [sqrt_le_iff]; norm_num)) (by norm_num) hf').2
  have h₃' := reduce h (by norm_num) h₃
  have ht : 0.506 * D + 0.59 * T + 1.38 * U < 0.375 := by
    linarith only [h₃', hU, hD]
  have hd' : D < 0.75 := by linarith only [ht, hU, hUT]
  refine ⟨ht, hd', hu₃, by linarith only [hHP, hd'], by linarith only [h₃, hU], ?_⟩
  linarith only [h₃, hU, hD, hHP, ht]

end Erdos1045.Cone
