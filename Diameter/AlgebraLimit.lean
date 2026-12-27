module

public import Diameter.Algebra
public import Mathlib.Algebra.Polynomial.Degree.TrailingDegree
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Topology.Algebra.Polynomial
public import Mathlib.Topology.Algebra.MvPolynomial
public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Mathlib.Analysis.Calculus.Deriv.Pi
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Passing from perturbed critical values to an exact polynomial

Given a nonnegative rational polynomial with bounded real zeros, we obtain
a polynomial vanishing at the maximum of a chosen coordinate on its zero set.
Taking the *first nonzero* coefficient in T avoids any assumption of isolated
or nonsingular critical points of the original polynomial.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Elimination

open Filter Topology MvPolynomial

lemma specialize_C (a : Polynomial ℚ) (t z : ℝ) :
    specialize t z (Polynomial.C a) = Polynomial.aeval z a := by
  simp [specialize]

lemma specialize_tendsto {t z : ℕ → ℝ} {a b : ℝ}
    (ht : Tendsto t atTop (𝓝 a)) (hz : Tendsto z atTop (𝓝 b)) (p : Params) :
    Tendsto (fun n => specialize (t n) (z n) p) atTop (𝓝 (specialize a b p)) := by
  induction p using Polynomial.induction_on' with
  | add _ _ h h' =>
    simp only [map_add]
    exact h.add h'
  | monomial i c =>
    simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, specialize_C,
      ← show T = Polynomial.X from rfl, specialize_T]
    have hc : Tendsto (fun n => Polynomial.aeval (z n) c) atTop (𝓝 (Polynomial.aeval b c)) :=
      c.continuousAt_aeval.tendsto.comp hz
    exact hc.mul (ht.pow i)

/-- A limit of branches of roots at nonzero T annihilates the trailing coefficient. -/
theorem trailing_zero {t z : ℕ → ℝ} {b : ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hz : Tendsto z atTop (𝓝 b))
    (ht0 : ∀ n, 0 < t n) (p : Params)
    (hp : ∀ᶠ n in atTop, specialize (t n) (z n) p = 0) :
    Polynomial.aeval b p.trailingCoeff = 0 := by
  let k := p.natTrailingDegree
  have hd : Polynomial.X ^ k ∣ p :=
    Polynomial.X_pow_dvd_iff.mpr fun _ h => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree h
  obtain ⟨q, hq⟩ := hd
  have hzq : ∀ᶠ n in atTop, specialize (t n) (z n) q = 0 := by
    filter_upwards [hp] with n hn
    rw [hq, map_mul, map_pow, show specialize (t n) (z n) Polynomial.X = t n from
      specialize_T _ _] at hn
    exact (mul_eq_zero.mp hn).resolve_left (pow_ne_zero _ (ht0 n).ne')
  have hlim := tendsto_nhds_unique_of_eventuallyEq (specialize_tendsto ht hz q)
    (tendsto_const_nhds (x := (0 : ℝ))) hzq
  have htq : p.trailingCoeff = q.coeff 0 := by
    change p.coeff k = q.coeff 0
    rw [hq]
    simpa only [zero_add] using Polynomial.coeff_X_pow_mul q k 0
  rw [htq]
  simpa [specialize] using hlim

variable {σ : Type*}

lemma continuous_value (g : MvPolynomial σ ℚ) :
    Continuous fun x : σ → ℝ => aeval x g := by
  simpa only [eval_map, aeval_def] using
    (MvPolynomial.map (algebraMap ℚ ℝ) g).continuous_eval

variable [DecidableEq σ]

lemma derivative_update (x : σ → ℝ) (i j : σ) :
    HasDerivAt (fun s => Function.update x i s j) (if j = i then (1 : ℝ) else 0) (x i) := by
  by_cases h : j = i
  · subst j
    simpa using hasDerivAt_id' (x i)
  · simpa [h] using hasDerivAt_const (x i) (x j)

/-- Formal partial derivatives give the derivative along a coordinate line. -/
lemma derivative_value (g : MvPolynomial σ ℚ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun s => aeval (Function.update x i s) g) (aeval x (pderiv i g)) (x i) := by
  induction g using MvPolynomial.induction_on with
  | C a =>
    simp only [aeval_C, pderiv_C, map_zero]
    exact hasDerivAt_const _ _
  | add _ _ h h' =>
    simp only [map_add]
    exact h.add h'
  | mul_X p j h =>
    simpa only [pderiv_mul, pderiv_X, Pi.single_apply, map_add, map_mul, aeval_X,
      Function.update_eq_self, apply_ite (aeval x), map_one, map_zero]
      using h.fun_mul (derivative_update x i j)

variable [Fintype σ]

/-- A separable penalty whose gradient is given by pure powers. -/
def powers (D : ℕ) (x : σ → ℝ) : ℝ :=
  ∑ i, x i ^ (D + 1) / ((D : ℝ) + 1)

omit [DecidableEq σ] in
lemma continuous_powers (D : ℕ) : Continuous (powers (σ := σ) D) := by
  unfold powers
  fun_prop

lemma derivative_powers (D : ℕ) (x : σ → ℝ) (i : σ) :
    HasDerivAt (fun s => powers D (Function.update x i s)) (x i ^ D) (x i) := by
  have hh (j : σ) (_ : j ∈ Finset.univ) :
      HasDerivAt (fun s => Function.update x i s j ^ (D + 1) / ((D : ℝ) + 1))
        (if j = i then x i ^ D else 0) (x i) := by
    have hj := ((derivative_update x i j).fun_pow (D + 1)).div_const ((D : ℝ) + 1)
    by_cases e : j = i
    · subst j
      have hn : (D : ℝ) + 1 ≠ 0 := by positivity
      simpa [mul_div_cancel_left₀ _ hn] using hj
    · simpa [e] using hj
  simpa only [powers, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using HasDerivAt.fun_sum hh

def gradient (g : MvPolynomial σ ℚ) (i : σ) := pderiv i g

def perturb (g : MvPolynomial σ ℚ) (v : σ) (D : ℕ) (t : ℝ) (x : σ → ℝ) : ℝ :=
  t ^ 2 * powers D x + (1 - t) * (aeval x g - t * x v)

omit [DecidableEq σ] in
lemma continuous_perturb (g : MvPolynomial σ ℚ) (v : σ) (D : ℕ) (t : ℝ) :
    Continuous (perturb g v D t) :=
  (continuous_const.mul (continuous_powers D)).add
    (continuous_const.mul ((continuous_value g).sub (continuous_const.mul (continuous_apply v))))

lemma stationary_of_isLocalMin {g : MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℝ} {x : σ → ℝ}
    (h : IsLocalMin (perturb g v D t) x) : Stationary (gradient g) v D t x := by
  intro i
  have hmin : IsLocalMin (perturb g v D t ∘ Function.update x i) (x i) := by
    apply IsLocalMin.comp_continuous
    · simpa using h
    · exact (hasDerivAt_update x i (x i)).continuousAt
  have hder := ((derivative_powers D x i).const_mul (t ^ 2)).add
    (((derivative_value g x i).sub ((derivative_update x i v).const_mul t)).const_mul (1 - t))
  have hz := hmin.hasDerivAt_eq_zero hder
  simpa [gradient, mul_ite] using hz

omit [DecidableEq σ] in
lemma perturb_tendsto (g : MvPolynomial σ ℚ) (v : σ) (D : ℕ)
    {t : ℕ → ℝ} {f : ℕ → σ → ℝ} {x : σ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => perturb g v D (t n) (f n)) atTop (𝓝 (aeval x g)) := by
  have hp := (continuous_powers D).continuousAt.tendsto.comp hf
  have hg := (continuous_value g).continuousAt.tendsto.comp hf
  have hv := (continuous_apply v).continuousAt.tendsto.comp hf
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [perturb, Function.comp_apply, zero_pow (by decide : 2 ≠ 0), zero_mul, one_mul, zero_add, sub_zero]
    using ((ht.pow 2).mul hp).add ((h1.sub ht).mul (hg.sub (ht.mul hv)))

omit [DecidableEq σ] in
lemma perturb_compare {g : MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℝ} {x u : σ → ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 ≤ aeval x g) (hu : aeval u g = 0)
    (h : perturb g v D t x ≤ perturb g v D t u) :
    (1 - t) * (u v - x v) ≤ t * (powers D u - powers D x) := by
  unfold perturb at h
  rw [hu] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [h, mul_nonneg (sub_nonneg.mpr ht') hx]

omit [DecidableEq σ] in
lemma limit_optimal {g : MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℕ → ℝ}
    {f : ℕ → σ → ℝ} {x u : σ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ n, 0 < t n) (ht1 : ∀ n, t n ≤ 1)
    (hf : Tendsto f atTop (𝓝 x)) (hn : ∀ y : σ → ℝ, 0 ≤ aeval y g) (hu : aeval u g = 0)
    (hh : ∀ n, perturb g v D (t n) (f n) ≤ perturb g v D (t n) u) :
    aeval x g = 0 ∧ u v ≤ x v := by
  constructor
  · have h := le_of_tendsto_of_tendsto' (perturb_tendsto g v D ht hf)
      (perturb_tendsto g v D ht (tendsto_const_nhds (x := u))) hh
    exact le_antisymm (h.trans_eq hu) (hn x)
  · have hp := (continuous_powers D).continuousAt.tendsto.comp hf
    have hv := (continuous_apply v).continuousAt.tendsto.comp hf
    have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    have hv' := (tendsto_const_nhds (x := u v)).sub hv
    have hp' := (tendsto_const_nhds (x := powers D u)).sub hp
    have h := le_of_tendsto_of_tendsto' (ht'.mul hv') (ht.mul hp') fun n =>
      perturb_compare (ht0 n) (ht1 n) (hn _) hu (hh n)
    simpa using h

/-- A uniform degree for the gradient equations. -/
def exponent (g : MvPolynomial σ ℚ) : ℕ :=
  Finset.univ.sup fun i => (gradient g i).totalDegree

omit [DecidableEq σ] in
lemma gradient_degree (g : MvPolynomial σ ℚ) (i : σ) :
    (gradient g i).totalDegree ≤ exponent g :=
  Finset.le_sup (f := fun j => (gradient g j).totalDegree) (Finset.mem_univ i)

/-- The first nonvanishing coefficient in the perturbation parameter. -/
def valuePolynomial (g : MvPolynomial σ ℚ) (v : σ) : Polynomial ℚ :=
  (eliminant (gradient g) v (exponent g)).trailingCoeff

theorem valuePolynomial_ne_zero (g : MvPolynomial σ ℚ) (v : σ) :
    valuePolynomial g v ≠ 0 :=
  Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (eliminant_ne_zero _ _ _)

/-- On the zero set of a nonnegative polynomial, a maximal coordinate
annihilates the eliminant. The compact set K is used only to find minimizers
and may be any compact neighborhood of the real zero set. -/
theorem valuePolynomial_zero (g : MvPolynomial σ ℚ) (v : σ)
    (hn : ∀ y : σ → ℝ, 0 ≤ aeval y g)
    (K : Set (σ → ℝ)) (hK : IsCompact K)
    (hint : ∀ y : σ → ℝ, aeval y g = 0 → K ∈ 𝓝 y)
    (u : σ → ℝ) (hu : aeval u g = 0)
    (hmax : ∀ y : σ → ℝ, aeval y g = 0 → y v ≤ u v) :
    Polynomial.aeval (u v) (valuePolynomial g v) = 0 := by
  let D := exponent g
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have huK : u ∈ K := mem_of_mem_nhds (hint u hu)
  choose f hf hmin using fun n : ℕ =>
    hK.exists_isMinOn ⟨u, huK⟩ (continuous_perturb g v D (r n)).continuousOn
  obtain ⟨x, _, φ, hφ, hfx⟩ := hK.tendsto_subseq hf
  let t := r ∘ φ
  have ht : Tendsto t atTop (𝓝 0) := hr.comp hφ.tendsto_atTop
  have ht0 : ∀ n, 0 < t n := by intro n; dsimp [t, r]; positivity
  have ht1 : ∀ n, t n ≤ 1 := by
    intro n
    dsimp [t, r]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  have hx := limit_optimal (v := v) (D := D) ht ht0 ht1 hfx hn hu
    (fun n => hmin (φ n) huK)
  have hxv := le_antisymm (hmax x hx.1) hx.2
  have hxK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr (hint _ hx.1)
  have hyK : ∀ᶠ n in atTop, (f ∘ φ) n ∈ interior K :=
    hfx.eventually (isOpen_interior.eventually_mem hxK)
  let z := fun n => t n + (1 - t n) * (f ∘ φ) n v
  have hz : Tendsto z atTop (𝓝 (u v)) := by
    have hv := (continuous_apply v).continuousAt.tendsto.comp hfx
    simpa [hxv, z] using ht.add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul hv)
  apply trailing_zero ht hz ht0
  filter_upwards [hyK] with n hn'
  have hloc := (hmin (φ n)).isLocalMin (mem_interior_iff_mem_nhds.mp hn')
  exact eliminant_zero (gradient_degree g) (stationary_of_isLocalMin hloc)

end Erdos1045.Elimination
