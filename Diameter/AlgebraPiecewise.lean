module

public import Diameter.AlgebraDegree
public import Mathlib.Order.Filter.Finite
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# Elimination with local polynomial majorants

A continuous penalty can be handled using finitely many polynomials touching
it from above. At a local minimum of its perturbation, the corresponding
perturbed majorant has a local minimum too. A single majorant recurs along
a subsequence, so one polynomial system controls all observables.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Elimination

open MvPolynomial Filter Topology

variable {σ ι : Type*} [Fintype σ] [DecidableEq σ] [Fintype ι]

def fixedPoly (g : MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    Polynomial ℚ :=
  (canonDet (gradient g) v D p).trailingCoeff

theorem fixedPoly_ne_zero (g : MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    fixedPoly g v D p ≠ 0 :=
  Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (canonDet_ne_zero _ _ _ _)

theorem fixedPoly_degree (g : MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    (fixedPoly g v D p).natDegree ≤ D ^ Fintype.card σ :=
  canonDet_zBound (gradient g) v D p _

omit [Fintype σ] [DecidableEq σ] in
theorem gradient_le_of_degree_le (g : MvPolynomial σ ℚ) (D : ℕ)
    (hg : g.totalDegree ≤ D + 1) (i : σ) : (gradient g i).totalDegree ≤ D := by
  apply Finset.sup_le
  intro m hm
  have hm' : m + Finsupp.single i 1 ∈ g.support := by
    apply mem_support_iff.mpr
    intro hc
    have he := mem_support_iff.mp hm
    rw [gradient, coeff_pderiv, hc, zero_mul] at he
    exact he rfl
  have h : (m + Finsupp.single i 1).degree ≤ D + 1 := (le_totalDegree hm').trans hg
  rw [map_add, Finsupp.degree_single] at h
  exact Nat.le_of_succ_le_succ h

def bias (G : (σ → ℝ) → ℝ) (v : σ) (D : ℕ) (t : ℝ) (x : σ → ℝ) : ℝ :=
  t ^ 2 * powers D x + (1 - t) * (G x - t * x v)

omit [DecidableEq σ] in
lemma continuous_bias {G : (σ → ℝ) → ℝ} (hG : Continuous G) (v : σ) (D : ℕ) (t : ℝ) :
    Continuous (bias G v D t) :=
  (continuous_const.mul (continuous_powers D)).add
    (continuous_const.mul (hG.sub (continuous_const.mul (continuous_apply v))))

omit [DecidableEq σ] in
lemma bias_tendsto {G : (σ → ℝ) → ℝ} (hG : Continuous G) (v : σ) (D : ℕ)
    {t : ℕ → ℝ} {f : ℕ → σ → ℝ} {x : σ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (hf : Tendsto f atTop (𝓝 x)) :
    Tendsto (fun n => bias G v D (t n) (f n)) atTop (𝓝 (G x)) := by
  have hp := (continuous_powers D).continuousAt.tendsto.comp hf
  have hg := hG.continuousAt.tendsto.comp hf
  have hv := (continuous_apply v).continuousAt.tendsto.comp hf
  have h1 : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  simpa only [bias, Function.comp_apply, zero_pow (by decide : 2 ≠ 0), zero_mul, one_mul,
      zero_add, sub_zero] using ((ht.pow 2).mul hp).add ((h1.sub ht).mul (hg.sub (ht.mul hv)))

omit [DecidableEq σ] in
lemma bias_compare {G : (σ → ℝ) → ℝ} {v : σ} {D : ℕ} {t : ℝ} {x u : σ → ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (hx : 0 ≤ G x) (hu : G u = 0)
    (h : bias G v D t x ≤ bias G v D t u) :
    (1 - t) * (u v - x v) ≤ t * (powers D u - powers D x) := by
  unfold bias at h
  rw [hu] at h
  apply (mul_le_mul_iff_right₀ ht).mp
  linarith only [h, mul_nonneg (sub_nonneg.mpr ht') hx]

omit [DecidableEq σ] in
lemma bias_limit {G : (σ → ℝ) → ℝ} (hG : Continuous G)
    {v : σ} {D : ℕ} {t : ℕ → ℝ} {f : ℕ → σ → ℝ} {x u : σ → ℝ}
    (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ n, 0 < t n) (ht1 : ∀ n, t n ≤ 1)
    (hf : Tendsto f atTop (𝓝 x)) (hn : ∀ y, 0 ≤ G y) (hu : G u = 0)
    (hh : ∀ n, bias G v D (t n) (f n) ≤ bias G v D (t n) u) :
    G x = 0 ∧ u v ≤ x v := by
  constructor
  · have h := le_of_tendsto_of_tendsto' (bias_tendsto hG v D ht hf)
      (bias_tendsto hG v D ht (tendsto_const_nhds (x := u))) hh
    exact le_antisymm (h.trans_eq hu) (hn x)
  · have hp := (continuous_powers D).continuousAt.tendsto.comp hf
    have hv := (continuous_apply v).continuousAt.tendsto.comp hf
    have ht' := (tendsto_const_nhds (x := (1 : ℝ))).sub ht
    have hv' := (tendsto_const_nhds (x := u v)).sub hv
    have hp' := (tendsto_const_nhds (x := powers D u)).sub hp
    have h := le_of_tendsto_of_tendsto' (ht'.mul hv') (ht.mul hp') fun n =>
      bias_compare (ht0 n) (ht1 n) (hn _) hu (hh n)
    simpa using h

omit [DecidableEq σ] in
lemma local_of_majorant {G : (σ → ℝ) → ℝ} {v : σ} {D : ℕ} {t : ℝ} {x : σ → ℝ}
    {p : MvPolynomial σ ℚ} (ht : t ≤ 1) (hmin : IsLocalMin (bias G v D t) x)
    (heq : G x = aeval x p) (hle : ∀ᶠ y in 𝓝 x, G y ≤ aeval y p) :
    IsLocalMin (perturb p v D t) x := by
  change ∀ᶠ y in 𝓝 x, perturb p v D t x ≤ perturb p v D t y
  change ∀ᶠ y in 𝓝 x, bias G v D t x ≤ bias G v D t y at hmin
  filter_upwards [hmin, hle] with y h hy
  unfold bias at h
  rw [heq] at h
  apply h.trans
  unfold perturb
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (sub_le_sub hy le_rfl) (sub_nonneg.mpr ht))

/-- The minimizing sequence only needs one of the compatible polynomial
majorants on a subsequence. Closed incidence ensures it remains admissible
at the selected limit. -/
theorem piecewise_recovery (G : (σ → ℝ) → ℝ) (g : ι → MvPolynomial σ ℚ)
    (admissible : ι → (σ → ℝ) → Prop) (v : σ) (D : ℕ)
    (hG : Continuous G) (hn : ∀ y, 0 ≤ G y)
    (hclosed : ∀ a, IsClosed {x | admissible a x})
    (hloc : ∀ x : σ → ℝ, ∃ a, admissible a x ∧ G x = aeval x (g a) ∧
      ∀ᶠ y in 𝓝 x, G y ≤ aeval y (g a))
    (hdeg : ∀ a, (g a).totalDegree ≤ D + 1)
    (K : Set (σ → ℝ)) (hK : IsCompact K)
    (hint : ∀ y, G y = 0 → K ∈ 𝓝 y)
    (u : σ → ℝ) (hu : G u = 0)
    (hmax : ∀ y, G y = 0 → y v ≤ u v) :
    ∃ (x : σ → ℝ) (a : ι), G x = 0 ∧ x v = u v ∧ admissible a x ∧
      ∀ p : MvPolynomial σ ℚ, Polynomial.aeval (aeval x p) (fixedPoly (g a) v D p) = 0 := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have huK : u ∈ K := mem_of_mem_nhds (hint u hu)
  choose f hf hmin using fun n : ℕ =>
    hK.exists_isMinOn ⟨u, huK⟩ (continuous_bias hG v D (r n)).continuousOn
  obtain ⟨x, _, φ, hφ, hfx⟩ := hK.tendsto_subseq hf
  let t := r ∘ φ
  have ht : Tendsto t atTop (𝓝 0) := hr.comp hφ.tendsto_atTop
  have ht0 : ∀ n, 0 < t n := by intro n; dsimp [t, r]; positivity
  have ht1 : ∀ n, t n ≤ 1 := by
    intro n
    dsimp [t, r]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  have hx := bias_limit hG (v := v) (D := D) ht ht0 ht1 hfx hn hu
    (fun n => hmin (φ n) huK)
  have hxv := le_antisymm (hmax x hx.1) hx.2
  have hxK : x ∈ interior K := mem_interior_iff_mem_nhds.mpr (hint _ hx.1)
  have hyK : ∀ᶠ n in atTop, (f ∘ φ) n ∈ interior K :=
    hfx.eventually (isOpen_interior.eventually_mem hxK)
  have hb : ∀ᶠ n in atTop, ∃ a, admissible a ((f ∘ φ) n) ∧
      Stationary (gradient (g a)) v D (t n) ((f ∘ φ) n) := by
    filter_upwards [hyK] with n hn'
    have hl := (hmin (φ n)).isLocalMin (mem_interior_iff_mem_nhds.mp hn')
    obtain ⟨a, ha, he, hle⟩ := hloc ((f ∘ φ) n)
    exact ⟨a, ha, stationary_of_isLocalMin (local_of_majorant (ht1 n) hl he hle)⟩
  obtain ⟨a, ha⟩ := frequently_exists.mp hb.frequently
  obtain ⟨ψ, hψ, hrec⟩ := exists_seq_forall_of_frequently ha
  have hy := hfx.comp hψ
  have hadm : admissible a x :=
    (hclosed a).mem_of_tendsto hy (Eventually.of_forall fun n => (hrec n).1)
  refine ⟨x, a, hx.1, hxv, hadm, fun p => ?_⟩
  let z := fun n => (t ∘ ψ) n + (1 - (t ∘ ψ) n) * aeval (((f ∘ φ) ∘ ψ) n) p
  have ht' := ht.comp hψ
  have hz : Tendsto z atTop (𝓝 (aeval x p)) := by
    have hp := (continuous_value p).continuousAt.tendsto.comp hy
    simpa [z] using ht'.add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht').mul hp)
  apply trailing_zero ht' hz (fun n => ht0 (ψ n))
  exact Eventually.of_forall fun n => canonDet_zero
    (gradient_le_of_degree_le (g a) D (hdeg a)) (hrec n).2 p

end Erdos1045.Elimination
