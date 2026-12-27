module

public import Diameter.Defs
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Tactic.GCongr
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Positivity
import Diameter.BuildAfterWordAngular

@[expose] public section

noncomputable section

namespace Erdos1045.Frozen

/-- Uniform upper bounds on inverse order and inverse square root of order. -/
theorem inverse_bounds {n : ℝ} (hn : 128 ≤ n) :
    0 ≤ 1 / n ∧ 1 / n ≤ 1 / 128 ∧ 0 ≤ 1 / Real.sqrt n ∧ 1 / Real.sqrt n ≤ 0.08842 := by
  have hn₀ : 0 < n := by linarith
  have hroot : 11.31 ≤ Real.sqrt n := by
    apply (Real.le_sqrt (by norm_num) hn₀.le).mpr
    norm_num
    linarith
  refine ⟨by positivity, one_div_le_one_div_of_le (by norm_num) hn, by positivity, ?_⟩
  exact (one_div_le_one_div_of_le (by norm_num) hroot).trans (by norm_num)

/-- Here t = 1/n and r = 1/√n. The two functions bound scaled norms of p'. -/
def rmsP (q r : ℝ) := 0.923 + q * r
def supP (q t : ℝ) := 0.653 + 1.415 * q * t

theorem first_derivative {t r q : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 128)
    (hr : 0 ≤ r) (hr' : r ≤ 0.08842) (hq : 0 ≤ q)
    (h : q ≤ 1.00002 * 18.51 * r / 6.28 + 38 * 1.01 * t / 6.28 +
      54 * 0.923 * t * r + 54 * t ^ 2 * q) :
    q < 0.35 ∧ rmsP q r < 0.955 ∧ supP q t < 0.658 := by
  have h₁ : q ≤ 1.00002 * 18.51 * 0.08842 / 6.28 + 38 * 1.01 * (1 / 128) / 6.28 +
      54 * 0.923 * (1 / 128) * 0.08842 + 54 * (1 / 128) ^ 2 * q := by
    exact h.trans (by gcongr)
  have h₂ : q < 0.35 := by linarith only [h₁]
  refine ⟨h₂, ?_, ?_⟩
  · unfold rmsP
    exact lt_of_le_of_lt
      (show 0.923 + q * r ≤ 0.923 + 0.35 * 0.08842 by gcongr) (by norm_num)
  · unfold supP
    exact lt_of_le_of_lt
      (show 0.653 + 1.415 * q * t ≤ 0.653 + 1.415 * 0.35 * (1 / 128) by gcongr)
      (by norm_num)

/-- Joint bound for the DD, Dh, Dr and hh entries of the Hessian. -/
def smallTerms (t r p : ℝ) : ℝ :=
  0.01 * 13.1 / 6.28 *
    (18.51 * t ^ 2 * r + 2 * 1.01 * t + 2 * 6.29 * p * t * r) +
  20 * 4.3 * 1.01 * t ^ 2 / 6.28

def rmsTerms (t r p m : ℝ) : ℝ :=
  1.00002 * 4 * 5.657 * r / 12.56 + smallTerms t r p +
    2.02 * 4.3 * p * r + 0.501 * 6.29 * p * m * r

def meanTerms (t r p : ℝ) : ℝ :=
  1.00002 * 32 * t / 12.56 + smallTerms t r p +
    2.02 * 1.01 * p * r + 0.501 * 6.29 * p ^ 2 * t

/-- Absorb the implicit r'' term in the rms inequality before using it in the mean. -/
theorem second_derivative {t r p m d a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 128)
    (hr : 0 ≤ r) (hr' : r ≤ 0.08842) (hp : 0 ≤ p) (hp' : p ≤ 0.955)
    (hm : 0 ≤ m) (hm' : m ≤ 0.658) (hd : 0 ≤ d)
    (h₂ : d ≤ rmsTerms t r p m + 54 * t ^ 2 * d)
    (h₁ : a ≤ meanTerms t r p + 54 * t ^ 2 * d) : d < 1.10 ∧ a < 0.225 := by
  have h₃ : rmsTerms t r p m ≤ rmsTerms (1 / 128) 0.08842 0.955 0.658 := by
    unfold rmsTerms smallTerms
    gcongr
  have h₄ : meanTerms t r p ≤ meanTerms (1 / 128) 0.08842 0.955 := by
    unfold meanTerms smallTerms
    gcongr
  have h₅ : rmsTerms t r p m ≤ 1.070 := h₃.trans (by norm_num [rmsTerms, smallTerms])
  have h₆ : meanTerms t r p ≤ 0.217 := h₄.trans (by norm_num [meanTerms, smallTerms])
  have h₇ : 54 * t ^ 2 * d ≤ 54 * (1 / 128) ^ 2 * d := by gcongr
  constructor <;> linarith only [h₂, h₁, h₅, h₆, h₇]

theorem energy_curvature {q a V : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.35) (ha : a ≤ 0.225)
    (hV : V ≤ 0.251 * q ^ 2 + 0.63 * 1.8 * a) : V < 0.29 := by
  calc
    V ≤ 0.251 * 0.35 ^ 2 + 0.63 * 1.8 * 0.225 := hV.trans (by gcongr)
    _ < 0.29 := by norm_num

/-- Bounds on the sup and Euclidean chord norms of the perturbation. -/
theorem chord_size {t e E : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 128)
    (he : e ≤ 0.64 * (8 * t) + 34.4 * t ^ 2 + (1 + 1.415) * 1.8 * t + 0.653 * (5 * t))
    (hE : E ≤ (1 + 1.4 * 34.4 * t ^ 2) * 8 * t + 0.708 * 1.8 + 1.234 * 5 * t) :
    e < 0.104 ∧ E < 1.4 := by
  constructor
  · calc
      e ≤ 0.64 * (8 * (1 / 128)) + 34.4 * (1 / 128) ^ 2 +
          (1 + 1.415) * 1.8 * (1 / 128) + 0.653 * (5 * (1 / 128)) := he.trans (by gcongr)
      _ < 0.104 := by norm_num
  · calc
      E ≤ (1 + 1.4 * 34.4 * (1 / 128) ^ 2) * 8 * (1 / 128) +
          0.708 * 1.8 + 1.234 * 5 * (1 / 128) := hE.trans (by gcongr)
      _ < 1.4 := by norm_num

/-- Perturbation of the angular and mean contribution to the curvature. -/
theorem angular_change {t d a : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1 / 128)
    (hd₀ : 0 ≤ d) (hd : d ≤ 2 * 4.3 * t + 4.3 * t * (1.01 * 0.708 + 4.3 * 8 * t ^ 2))
    (ha : a ≤ 0.509 * (34.4 * t ^ 2) ^ 2 + 2 * (2 + 68.8 * t ^ 2) * (68.8 * t ^ 2) +
      2 * ((1 + 1.4 * 34.4 * t ^ 2) * 8 * t) * d) : d < 0.1 ∧ a < 0.04 := by
  have hd' : d < 0.1 := by
    calc
      d ≤ 2 * 4.3 * (1 / 128) + 4.3 * (1 / 128) *
          (1.01 * 0.708 + 4.3 * 8 * (1 / 128) ^ 2) := hd.trans (by gcongr)
      _ < 0.1 := by norm_num
  refine ⟨hd', ?_⟩
  calc
    a ≤ 0.509 * (34.4 * (1 / 128) ^ 2) ^ 2 +
        2 * (2 + 68.8 * (1 / 128) ^ 2) * (68.8 * (1 / 128) ^ 2) +
        2 * ((1 + 1.4 * 34.4 * (1 / 128) ^ 2) * 8 * (1 / 128)) * 0.1 :=
      ha.trans (by gcongr)
    _ < 0.04 := by norm_num

/-- Controls the second derivative of the log tail from chord derivative estimates. -/
theorem tail_cost {q d R : ℝ} (hq : 0 ≤ q) (hq' : q ≤ 0.35) (hd : d ≤ 1.10)
    (hR : R ≤ 2 * (1 / (1 - 0.104) ^ 2 - 1) *
        (1.52 + 2 * 1.234 * 0.708 * q + q ^ 2 / 2) +
      2 * (0.1 + 0.708 * d) * 0.104 * 1.4 / (1 - 0.104)) :
    R < 1.37 := by
  have c : 0 ≤ 2 * (1 / (1 - 0.104 : ℝ) ^ 2 - 1) := by norm_num
  calc
    R ≤ 2 * (1 / (1 - 0.104) ^ 2 - 1) *
          (1.52 + 2 * 1.234 * 0.708 * 0.35 + 0.35 ^ 2 / 2) +
        2 * (0.1 + 0.708 * 1.10) * 0.104 * 1.4 / (1 - 0.104) := hR.trans (by gcongr)
    _ < 1.37 := by norm_num

/-- Curvature in every normalized direction in the chart. -/
theorem negative_curvature {u b A V R μ : ℝ} (h : u ^ 2 + b ^ 2 = 1)
    (hA : A < 0.04) (hV : V < 0.29) (hR : R < 1.37)
    (hμ : μ ≤ -2 * u ^ 2 + A + V - 2 * b ^ 2 + R) : μ < -0.30 := by
  linarith only [h, hA, hV, hR, hμ]

/-- Two stationary endpoints are impossible on a segment of strictly negative curvature. -/
theorem separate_stationary {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn (deriv f) (Set.Icc a b))
    (h : ∀ x ∈ Set.Ioo a b, deriv (deriv f) x < 0) :
    deriv f a ≠ deriv f b := by
  have hs : StrictAntiOn (deriv f) (Set.Icc a b) :=
    strictAntiOn_of_deriv_neg (convex_Icc a b) hc (by rwa [interior_Icc])
  exact (hs (Set.left_mem_Icc.mpr hab.le) (Set.right_mem_Icc.mpr hab.le) hab).ne'

/-- The segment between putative optimizers need only preserve feasibility locally
at its endpoints. In the interior only the analytic curvature estimate is needed. -/
theorem unique_local_max {ι : Type*} {s : Set ι}
    (h : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → ∃ (f : ℝ → ℝ) (a b : ℝ),
      a < b ∧ IsLocalMax f a ∧ IsLocalMax f b ∧ ContinuousOn (deriv f) (Set.Icc a b) ∧
      ∀ t ∈ Set.Ioo a b, deriv (deriv f) t < 0) :
    s.Subsingleton := by
  intro x hx y hy
  by_contra hne
  obtain ⟨f, a, b, hab, ha, hb, hc, hh⟩ := h x hx y hy hne
  exact separate_stationary hab hc hh (ha.deriv_eq_zero.trans hb.deriv_eq_zero.symm)

end Erdos1045.Frozen