module

public import Diameter.AlgebraPiecewise
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# An auxiliary coordinate which may escape to infinity

The real zero locus need only approach the desired value. We allow an
additional coordinate, truncate the search by a radius growing like 1/T, and
use an even power penalty to force eventual interiority. Only the projection
of the minimizers needs a convergent subsequence.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Elimination

open Filter Topology MvPolynomial

variable {σ : Type*} [Fintype σ]

theorem powers_nonneg {D : ℕ} (he : Even (D + 1)) (x : σ → ℝ) :
    0 ≤ powers D x :=
  Finset.sum_nonneg fun _ _ => div_nonneg (he.pow_nonneg _) (by positivity)

/-- The boundary of the auxiliary ball has penalty bounded away from zero. -/
lemma small_power_interior {D : ℕ} (he : Even (D + 1)) (hd : 1 ≤ D)
    {x : σ → ℝ} {t : ℝ} (ht : 0 < t) (ht' : t ≤ 1)
    (h : t ^ 2 * powers D x < 1 / ((D : ℝ) + 1)) :
    ‖x‖ < 1 / t := by
  have ht1 : 1 ≤ 1 / t := (one_le_div ht).mpr ht'
  rw [pi_norm_lt_iff (by positivity)]
  intro i
  rw [Real.norm_eq_abs]
  by_contra! hi
  have hle : (1 / t) ^ 2 ≤ x i ^ (D + 1) := by
    rw [← he.pow_abs]
    exact (pow_le_pow_left₀ (by positivity) hi 2).trans
      (pow_le_pow_right₀ (ht1.trans hi) (by omega))
  have hm : x i ^ (D + 1) / ((D : ℝ) + 1) ≤ powers D x :=
    Finset.single_le_sum (f := fun j => x j ^ (D + 1) / ((D : ℝ) + 1))
      (fun _ _ => div_nonneg (he.pow_nonneg _) (by positivity)) (Finset.mem_univ i)
  apply h.not_ge
  calc
    1 / ((D : ℝ) + 1) = t ^ 2 * ((1 / t) ^ 2 / ((D : ℝ) + 1)) := by field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      ((div_le_div_of_nonneg_right hle (by positivity)).trans hm) (sq_nonneg _)

def forgetAux (x : Option σ → ℝ) : σ → ℝ := x ∘ some

omit [Fintype σ] in
lemma continuous_forgetAux : Continuous (forgetAux (σ := σ)) :=
  continuous_pi fun i => continuous_apply (some i)

def truncBall (K : Set (σ → ℝ)) (k : ℕ) : Set (Option σ → ℝ) :=
  (forgetAux ⁻¹' K) ∩ Metric.closedBall 0 ((k : ℝ) + 1)

lemma eventually_truncBall {K : Set (σ → ℝ)} {x : Option σ → ℝ}
    (hx : forgetAux x ∈ K) : ∀ᶠ k in atTop, x ∈ truncBall K k := by
  filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop ‖x‖)] with k hk
  refine ⟨hx, ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  exact hk.trans (le_add_of_nonneg_right zero_le_one)

/-- At a trial point the two nonnegative parts sum to a quantity tending to zero. -/
lemma vanishing_cost {g : MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℕ → ℝ}
    {f : ℕ → σ → ℝ} {y : σ → ℝ} {a : ℝ}
    (he : Even (D + 1)) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x g)
    (ht : Tendsto t atTop (𝓝 0)) (ht1 : ∀ k, t k ≤ 1)
    (hv : Tendsto (fun k => f k v) atTop (𝓝 a))
    (hy : aeval y g = 0)
    (h : ∀ᶠ k in atTop, perturb g v D (t k) (f k) ≤ perturb g v D (t k) y) :
    Tendsto (fun k => t k ^ 2 * powers D (f k) + (1 - t k) * aeval (f k) g) atTop (𝓝 0) := by
  have hp := perturb_tendsto g v D ht (tendsto_const_nhds (x := y))
  rw [hy] at hp
  have hb := hp.add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul (ht.mul hv))
  simp only [zero_mul, mul_zero, add_zero] at hb
  refine squeeze_zero' (Eventually.of_forall fun k =>
    add_nonneg (mul_nonneg (sq_nonneg _) (powers_nonneg he _))
      (mul_nonneg (sub_nonneg.mpr (ht1 k)) (hn _))) ?_ hb
  filter_upwards [h] with k hk
  unfold perturb at *
  linarith only [hk]

lemma limit_ge_competitor {g : MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℕ → ℝ}
    {f : ℕ → σ → ℝ} {y : σ → ℝ} {a : ℝ}
    (he : Even (D + 1)) (hn : ∀ x : σ → ℝ, 0 ≤ aeval x g)
    (ht : Tendsto t atTop (𝓝 0)) (ht0 : ∀ k, 0 < t k) (ht1 : ∀ k, t k ≤ 1)
    (hv : Tendsto (fun k => f k v) atTop (𝓝 a))
    (hy : aeval y g = 0)
    (h : ∀ᶠ k in atTop, perturb g v D (t k) (f k) ≤ perturb g v D (t k) y) :
    y v ≤ a := by
  have hl := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul
    ((tendsto_const_nhds (x := y v)).sub hv)
  have hr := ht.mul (tendsto_const_nhds (x := powers D y))
  have hle : ∀ᶠ k in atTop, (1 - t k) * (y v - f k v) ≤ t k * powers D y := by
    filter_upwards [h] with k hk
    exact (perturb_compare (ht0 k) (ht1 k) (hn _) hy hk).trans
      (mul_le_mul_of_nonneg_left (sub_le_self _ (powers_nonneg he _)) (ht0 k).le)
  simpa using le_of_tendsto_of_tendsto hl hr hle

variable [DecidableEq σ]

/-- The auxiliary variable is absent from each readout. -/
def projectedPoly (g : MvPolynomial (Option σ) ℚ) (v : σ) (D : ℕ)
    (p : MvPolynomial σ ℚ) : Polynomial ℚ :=
  fixedPoly g (some v) D (rename some p)

theorem projectedPoly_ne_zero (g : MvPolynomial (Option σ) ℚ) (v : σ) (D : ℕ)
    (p : MvPolynomial σ ℚ) : projectedPoly g v D p ≠ 0 :=
  fixedPoly_ne_zero _ _ _ _

theorem projectedPoly_degree (g : MvPolynomial (Option σ) ℚ) (v : σ) (D : ℕ)
    (p : MvPolynomial σ ℚ) :
    (projectedPoly g v D p).natDegree ≤ D ^ (Fintype.card σ + 1) := by
  rw [← Fintype.card_option]
  exact fixedPoly_degree _ _ _ _

/-- A single polynomial recovers all observables on the chosen projection,
even if an auxiliary coordinate of the minimizing sequence is unbounded. -/
theorem projected_recovery (g : MvPolynomial (Option σ) ℚ) (v : σ) (D : ℕ)
    (he : Even (D + 1)) (hd : 1 ≤ D) (hdeg : g.totalDegree ≤ D + 1)
    (hn : ∀ x : Option σ → ℝ, 0 ≤ aeval x g)
    (K : Set (σ → ℝ)) (hK : IsCompact K) (hK0 : (0 : σ → ℝ) ∈ K)
    (hint : ∀ x : Option σ → ℝ, forgetAux x ∈ K → aeval x g < 1 → K ∈ 𝓝 (forgetAux x))
    (L : (σ → ℝ) → ℝ) (hL : Continuous L) (hLn : ∀ y, 0 ≤ L y)
    (hLg : ∀ x : Option σ → ℝ, forgetAux x ∈ K → L (forgetAux x) ≤ aeval x g)
    (B : ℝ) (hB : ∀ y ∈ K, L y = 0 → y v ≤ B)
    (happ : ∀ b < B, ∃ x : Option σ → ℝ, forgetAux x ∈ K ∧ aeval x g = 0 ∧ b < x (some v)) :
    ∃ y ∈ K, L y = 0 ∧ y v = B ∧ ∀ p : MvPolynomial σ ℚ,
      Polynomial.aeval (aeval y p) (projectedPoly g v D p) = 0 := by
  let r := fun n : ℕ => 1 / ((n : ℝ) + 1)
  have hr : Tendsto r atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  have hc (n : ℕ) : IsCompact (truncBall K n) :=
    (isCompact_closedBall _ _).inter_left (hK.isClosed.preimage continuous_forgetAux)
  have hne (n : ℕ) : (truncBall K n).Nonempty := by
    refine ⟨0, hK0, ?_⟩
    rw [Metric.mem_closedBall, dist_self]
    positivity
  choose f hf hmin using fun n : ℕ =>
    (hc n).exists_isMinOn (hne n) (continuous_perturb g (some v) D (r n)).continuousOn
  obtain ⟨y, hy, φ, hφ, hfy⟩ := hK.tendsto_subseq
    (x := fun n => forgetAux (f n)) (fun n => (hf n).1)
  let t := r ∘ φ
  let Xs := f ∘ φ
  have hproj : Tendsto (fun n => forgetAux (Xs n)) atTop (𝓝 y) := hfy
  have hv : Tendsto (fun n => Xs n (some v)) atTop (𝓝 (y v)) :=
    (continuous_apply v).continuousAt.tendsto.comp hproj
  have ht : Tendsto t atTop (𝓝 0) := hr.comp hφ.tendsto_atTop
  have ht0 : ∀ n, 0 < t n := by intro n; dsimp [t, r]; positivity
  have ht1 : ∀ n, t n ≤ 1 := by
    intro n
    dsimp [t, r]
    exact (div_le_one (by positivity)).mpr (le_add_of_nonneg_left (by positivity))
  have hcmp (u : Option σ → ℝ) (hu : forgetAux u ∈ K) :
      ∀ᶠ n in atTop, perturb g (some v) D (t n) (Xs n) ≤ perturb g (some v) D (t n) u := by
    filter_upwards [hφ.tendsto_atTop.eventually (eventually_truncBall hu)] with n hn'
    exact hmin (φ n) hn'
  obtain ⟨u, hu, hu0, _⟩ := happ (B - 1) (sub_lt_self B one_pos)
  let cost := fun n => t n ^ 2 * powers D (Xs n) + (1 - t n) * aeval (Xs n) g
  have hc0 : Tendsto cost atTop (𝓝 0) :=
    vanishing_cost he hn ht ht1 hv hu0 (hcmp u hu)
  have hy0 : L y = 0 := by
    have hlim := ((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul
      (hL.continuousAt.tendsto.comp hproj)
    have hle : ∀ n, (1 - t n) * L (forgetAux (Xs n)) ≤ cost n := by
      intro n
      exact (mul_le_mul_of_nonneg_left (hLg _ (hf (φ n)).1)
        (sub_nonneg.mpr (ht1 n))).trans
          (le_add_of_nonneg_left (mul_nonneg (sq_nonneg _) (powers_nonneg he _)))
    exact le_antisymm (by simpa using le_of_tendsto_of_tendsto' hlim hc0 hle) (hLn y)
  have hyv : y v = B := by
    refine le_antisymm (hB y hy hy0) (le_of_not_gt ?_)
    intro hlt
    obtain ⟨u', hu', hu0', hv'⟩ := happ (y v) hlt
    exact hv'.not_ge (limit_ge_competitor he hn ht ht0 ht1 hv hu0' (hcmp u' hu'))
  have hs : ∀ᶠ n in atTop, Stationary (gradient g) (some v) D (t n) (Xs n) := by
    filter_upwards [hc0.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)),
      ht.eventually (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1/2)),
      hc0.eventually (eventually_lt_nhds (by positivity : (0 : ℝ) < 1 / ((D : ℝ) + 1)))]
      with n hcost htiny hpow
    have hp0 := mul_nonneg (sq_nonneg (t n)) (powers_nonneg he (Xs n))
    have hg1 : aeval (Xs n) g < 1 := by
      by_contra! hge
      have := mul_le_mul_of_nonneg_left hge (sub_nonneg.mpr (ht1 n))
      unfold cost at hcost
      linarith only [this, hp0, hcost, htiny]
    have hp1 := small_power_interior he hd (ht0 n) (ht1 n)
      (lt_of_le_of_lt (le_add_of_nonneg_right
        (mul_nonneg (sub_nonneg.mpr (ht1 n)) (hn (Xs n)))) hpow)
    have hrad : 1 / t n = (φ n : ℝ) + 1 := by simp [t, r]
    rw [hrad] at hp1
    have hb : Metric.closedBall (0 : Option σ → ℝ) ((φ n : ℝ) + 1) ∈ 𝓝 (Xs n) :=
      Metric.closedBall_mem_nhds_of_mem (by rwa [Metric.mem_ball, dist_zero_right])
    have hk : forgetAux ⁻¹' K ∈ 𝓝 (Xs n) :=
      continuous_forgetAux.continuousAt.preimage_mem_nhds (hint _ (hf (φ n)).1 hg1)
    exact stationary_of_isLocalMin ((hmin (φ n)).isLocalMin (inter_mem hk hb))
  refine ⟨y, hy, hy0, hyv, fun p => ?_⟩
  let z := fun n => t n + (1 - t n) * aeval (forgetAux (Xs n)) p
  have hz : Tendsto z atTop (𝓝 (aeval y p)) := by
    have hp := (continuous_value p).continuousAt.tendsto.comp hproj
    simpa [z] using ht.add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul hp)
  apply trailing_zero ht hz ht0
  filter_upwards [hs] with n hsn
  have hdet := canonDet_zero (gradient_le_of_degree_le g D hdeg) hsn (rename some p)
  rw [aeval_rename] at hdet
  exact hdet

end Erdos1045.Elimination
