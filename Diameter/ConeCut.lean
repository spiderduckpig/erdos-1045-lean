module

public import Diameter.ConeBootstrap
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildGroup0328

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real

variable {n D H U T Z μ M V R B r Lx Ly : ℝ}

/-- Weighted cut parameters. B denotes the sum of squared sines divided
by squared cyclic separations. V is the projected real energy. -/
structure CutData (H U T Z M V R B r : ℝ)
    (cap : ℝ := (2 * (1.645 * H / 128 + 0.0065 * T) + Z / 625) * 100 / 47) : Prop where
  z_nonneg : 0 ≤ Z
  m_nonneg : 0 ≤ M
  v_nonneg : 0 ≤ V
  reciprocal : 0 ≤ R
  sines : 0 ≤ B
  lengths : 0 ≤ r
  m_bound : M ≤ 3.1 * T
  r_bound : R ≤ 2.8 * T
  x_bound : V ≤ (√M + 0.19 * √Z)^2
  b_bound : B ≤ cap
  max_edge : r ≤ 1 + U + √(2 * U)

/-- Upper bound for the absolute force imbalance divided by the order. -/
def cutCost (H Z V R B r Lx Ly : ℝ) : ℝ :=
  √(Lx * V) + √(2 * H * Ly * r) + (4 * (R + Z * 100 / 47) + H) / 128 +
    2 / π * √(4.65 * R * B)

private theorem weighted_root {a b x y k : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hk : k ≤ 4 * a * b) :
    √(k * x * y) ≤ a * x + b * y := by
  apply (sqrt_le_left (by positivity)).mpr
  nlinarith only [sq_nonneg (a * x - b * y), mul_le_mul_of_nonneg_right hk (mul_nonneg hx hy)]

private theorem cross_error (hr : 0 ≤ R) (hb : 0 ≤ B) :
    2 / π * √(4.65 * R * B) ≤ 0.16 * R + 3 * B := by
  have hp : 2 / π ≤ 0.637 := (div_le_iff₀ pi_pos).mpr (by linarith [pi_gt_d2])
  have h : √(4.65 * R * B) ≤ 0.25 * R + 4.7 * B :=
    weighted_root (by norm_num) (by norm_num) hr hb (by norm_num)
  linarith only [h, hr, hb, mul_le_mul_of_nonneg_right hp (sqrt_nonneg (4.65 * R * B))]

private theorem CutData.real_part {cap : ℝ} (h : CutData H U T Z M V R B r cap) {x : ℝ}
    (hx : 0 ≤ x) (hlx : Lx ≤ x^2) :
    √(Lx * V) ≤ x * ((M * 5 / 14 + 0.7) + 0.19 * (Z * 5 / 12 + 0.6)) := by
  have hm := h.m_nonneg
  have hz := h.z_nonneg
  have hm' : √M ≤ M * 5 / 14 + 0.7 := by
    nlinarith only [sq_nonneg (√M - 1.4), sq_sqrt hm]
  have hz' : √Z ≤ Z * 5 / 12 + 0.6 := by
    nlinarith only [sq_nonneg (√Z - 1.2), sq_sqrt hz]
  calc
    √(Lx * V) ≤ √(x ^ 2 * (√M + 0.19 * √Z) ^ 2) :=
      sqrt_le_sqrt (mul_le_mul hlx h.x_bound h.v_nonneg (sq_nonneg _))
    _ = x * (√M + 0.19 * √Z) := by rw [← mul_pow, sqrt_sq (by positivity)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) hx

private theorem CutData.imag_part {cap : ℝ} (h : CutData H U T Z M V R B r cap) {a b : ℝ}
    (hH : 0 ≤ H) (hU : 0 ≤ U) (ha : 0 ≤ a) (hb : 0 ≤ b) (hly : Ly ≤ 2 * a * b) :
    √(2 * H * Ly * r) ≤ a * H + b * (1.08 + 7.25 * U) := by
  have hr : r ≤ 1.08 + 7.25 * U := by
    nlinarith only [h.max_edge, sq_sqrt (show 0 ≤ 2 * U by positivity),
      sq_nonneg (√(2 * U) - 0.16)]
  rw [mul_right_comm 2 H Ly]
  exact (weighted_root ha hb hH h.lengths (show 2 * Ly ≤ 4 * a * b by linarith)).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left hr hb))

/-- Excludes the closest possible short offset. -/
theorem cut_special (h : Budget n D H U T Z μ) (hl : Localized D H U T Z)
    (c : CutData H U T Z M V R B r) (hx : Lx ≤ 0.081) (hy : Ly ≤ 0.15) :
    cutCost H Z V R B r Lx Ly < 1.821 := by
  have h₁ := c.real_part (x := 0.285) (Lx := Lx) (by norm_num) (by linarith)
  have h₂ := c.imag_part h.edge h.entropy (a := 0.26) (b := 0.29) (Ly := Ly)
    (by norm_num) (by norm_num) (by linarith)
  have h₃ := cross_error c.reciprocal c.sines
  unfold cutCost
  linarith only [h₁, h₂, h₃, c.b_bound, c.r_bound, c.m_bound, hl.trade, hl.angular,
    h.nonneg, h.entropy, h.perimeter]

/-- A uniform cut bound for every remaining short offset. -/
theorem cut_general (h : Budget n D H U T Z μ) (hl : Localized D H U T Z)
    (c : CutData H U T Z M V R B r) (hx : Lx ≤ 0.27) (hy : Ly ≤ 0.36) :
    cutCost H Z V R B r Lx Ly < 2.553 := by
  have h₁ := c.real_part (x := 0.52) (Lx := Lx) (by norm_num) (by linarith)
  have h₂ := c.imag_part h.edge h.entropy (a := 0.41) (b := 0.44) (Ly := Ly)
    (by norm_num) (by norm_num) (by linarith)
  have h₃ := cross_error c.reciprocal c.sines
  unfold cutCost
  linarith only [h₁, h₂, h₃, c.b_bound, c.r_bound, c.m_bound, hl.trade, hl.angular,
    h.nonneg, h.entropy, h.perimeter]

/-- A shorter transfer up to layer twelve, with a uniform price. -/
abbrev ShortCutData (H U T Z M V R B r : ℝ) :=
  CutData H U T Z M V R B r ((2 * (1.645 * H / 128 + 0.012 * T) + Z / 169) * 100 / 47)

/-- Excludes the closest possible short offset. -/
theorem short_cut_special (h : Budget n D H U T Z μ) (hl : Localized D H U T Z)
    (c : ShortCutData H U T Z M V R B r) (hx : Lx ≤ 0.081) (hy : Ly ≤ 0.15) :
    cutCost H Z V R B r Lx Ly < 1.921 := by
  have h₁ := c.real_part (x := 0.285) (Lx := Lx) (by norm_num) (by linarith)
  have h₂ := c.imag_part h.edge h.entropy (a := 0.26) (b := 0.29) (Ly := Ly)
    (by norm_num) (by norm_num) (by linarith)
  have h₃ := cross_error c.reciprocal c.sines
  unfold cutCost
  linarith only [h₁, h₂, h₃, c.b_bound, c.r_bound, c.m_bound, hl.trade, hl.angular,
    h.nonneg, h.entropy, h.perimeter]

/-- A uniform cut bound for every remaining short offset. -/
theorem short_cut_general (h : Budget n D H U T Z μ) (hl : Localized D H U T Z)
    (c : ShortCutData H U T Z M V R B r) (hx : Lx ≤ 0.27) (hy : Ly ≤ 0.36) :
    cutCost H Z V R B r Lx Ly < 2.653 := by
  have h₁ := c.real_part (x := 0.52) (Lx := Lx) (by norm_num) (by linarith)
  have h₂ := c.imag_part h.edge h.entropy (a := 0.41) (b := 0.44) (Ly := Ly)
    (by norm_num) (by norm_num) (by linarith)
  have h₃ := cross_error c.reciprocal c.sines
  unfold cutCost
  linarith only [h₁, h₂, h₃, c.b_bound, c.r_bound, c.m_bound, hl.trade, hl.angular,
    h.nonneg, h.entropy, h.perimeter]

theorem cut_exclusion (h : Budget n D H U T Z μ) (hl : Localized D H U T Z)
    (c : CutData H U T Z M V R B r) {δ Δ : ℝ}
    (hcut : |δ| ≤ cutCost H Z V R B r Lx Ly)
    (hcase : (Δ = -2 ∧ Lx ≤ 0.081 ∧ Ly ≤ 0.15) ∨ (Δ ≤ -4 ∧ Lx ≤ 0.27 ∧ Ly ≤ 0.36)) :
    (n - 1) / n * Δ + δ < 0 := by
  have hb := (le_abs_self δ).trans hcut
  rcases hcase with ⟨rfl,hx,hy⟩ | ⟨hd,hx,hy⟩
  · linarith only [h.ratio, hb, cut_special h hl c hx hy]
  · have hr : 0 ≤ (n - 1) / n := by linarith [h.ratio]
    linarith only [h.ratio, hb, cut_general h hl c hx hy, mul_le_mul_of_nonneg_left hd hr]

end Erdos1045.Cone
