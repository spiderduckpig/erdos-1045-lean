module

public import Diameter.AlgebraValue

/-!
# A canonical coefficient matrix and simultaneous recovery

All eligible partial derivatives enter each stationary row with equal weight.
Only the remaining rows contain the value variable Z. The polynomial being
read off can be independent of the coordinate being maximized. This permits
simultaneous recovery of polynomial functions of one optimizing tuple.
-/

@[expose] public section

noncomputable section

namespace Erdos1045

open MvPolynomial Filter Topology

namespace Elimination

variable {σ : Type*} [Fintype σ]

/-- Variables whose D-th powers divide the row monomial. -/
def eligible (D : ℕ) (m : σ →₀ ℕ) : Finset σ :=
  Finset.univ.filter fun i => D ≤ m i

@[simp] lemma mem_eligible {D : ℕ} {m : σ →₀ ℕ} {i : σ} :
    i ∈ eligible D m ↔ D ≤ m i := by
  simp [eligible]

lemma eligible_nonempty_iff {D : ℕ} {m : σ →₀ ℕ} :
    (eligible D m).Nonempty ↔ ∃ i, D ≤ m i := by
  simp [Finset.Nonempty]

/-- The power required by the readout need only be allowed in low rows. -/
def truncation (D : ℕ) (p : MvPolynomial σ ℚ) : ℕ :=
  Fintype.card σ * (D - 1) + p.totalDegree

def readout (p : MvPolynomial σ ℚ) : MvPolynomial σ Params :=
  C (T - Z) + C (1 - T) * MvPolynomial.map liftCoeff p

variable [DecidableEq σ]

def canonRow (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ)
    (m : σ →₀ ℕ) : MvPolynomial σ Params :=
  if (eligible D m).Nonempty then
    ∑ i ∈ eligible D m, monomial (m - Finsupp.single i D) 1 * critical q v D i
  else
    monomial m 1 * readout p

def canonMatrix (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) :
    Matrix (simplex σ (truncation D p)) (simplex σ (truncation D p)) Params :=
  Matrix.of fun m k => (canonRow q v D p m.val).coeff k.val

def canonDet (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (p : MvPolynomial σ ℚ) : Params :=
  (canonMatrix q v D p).det

def diagFactor (D : ℕ) (m : σ →₀ ℕ) : ℝ :=
  if (eligible D m).Nonempty then (eligible D m).card else 1

omit [DecidableEq σ] in
lemma diagFactor_pos (D : ℕ) (m : σ →₀ ℕ) : 0 < diagFactor D m := by
  unfold diagFactor
  split
  next h => exact_mod_cast Finset.card_pos.mpr h
  next => exact one_pos

lemma canonRow_at_one (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ)
    (p : MvPolynomial σ ℚ) (m : σ →₀ ℕ) :
    MvPolynomial.map (specialize 1 0) (canonRow q v D p m) = monomial m (diagFactor D m) := by
  unfold canonRow diagFactor
  split
  · rw [map_sum]
    have hh (i : σ) (hi : i ∈ eligible D m) :
        MvPolynomial.map (specialize 1 0)
          (monomial (m - Finsupp.single i D) 1 * critical q v D i) = monomial m 1 := by
      have hle : Finsupp.single i D ≤ m :=
        Finsupp.single_le_iff.mpr (mem_eligible.mp hi)
      simp only [critical, map_mul, map_add, map_monomial, map_one, map_C, map_pow,
        specialize_T, one_pow, one_mul, map_X, map_sub, sub_self, zero_mul, add_zero]
      rw [← monomial_add_single, tsub_add_cancel_of_le hle]
    rw [Finset.sum_congr rfl hh, Finset.sum_const, ← map_nsmul, nsmul_eq_mul, mul_one]
  · simp [readout]

theorem canonDet_ne_zero (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ)
    (p : MvPolynomial σ ℚ) : canonDet q v D p ≠ 0 := by
  have hm : (specialize 1 0).mapMatrix (canonMatrix q v D p) =
      Matrix.diagonal (fun m => diagFactor D m.val) := by
    ext m k
    change specialize 1 0 ((canonRow q v D p m.val).coeff k.val) = _
    rw [← coeff_map, canonRow_at_one, coeff_monomial, Matrix.diagonal_apply]
    simp only [Subtype.val_inj]
  intro h
  have h0 := congrArg (specialize 1 0) h
  rw [canonDet, RingHom.map_det, hm, Matrix.det_diagonal, map_zero] at h0
  exact (Finset.prod_ne_zero_iff.mpr fun i _ => (diagFactor_pos D i.val).ne') h0

omit [Fintype σ] [DecidableEq σ] in
lemma readout_degree (p : MvPolynomial σ ℚ) : (readout p).totalDegree ≤ p.totalDegree := by
  unfold readout
  apply (totalDegree_add _ _).trans
  refine max_le (by rw [totalDegree_C]; exact Nat.zero_le _) ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, zero_add]
  exact Finset.sup_mono (support_map_subset liftCoeff p)

lemma canonRow_degree (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ)
    (p : MvPolynomial σ ℚ) (hD : ∀ i, (q i).totalDegree ≤ D)
    (m : σ →₀ ℕ) (hm : m.degree ≤ truncation D p) :
    (canonRow q v D p m).totalDegree ≤ truncation D p := by
  unfold canonRow
  split
  · apply totalDegree_finsetSum_le
    intro i hi
    have hle : Finsupp.single i D ≤ m := Finsupp.single_le_iff.mpr (mem_eligible.mp hi)
    apply (totalDegree_mul _ _).trans
    apply (add_le_add (totalDegree_monomial_le _ _) (critical_degree q v D hD _)).trans
    change (m - Finsupp.single i D).degree + D ≤ truncation D p
    simpa using (show (m - Finsupp.single i D).degree + (Finsupp.single i D).degree ≤
      truncation D p from by rw [← map_add, tsub_add_cancel_of_le hle]; exact hm)
  next h =>
    apply (totalDegree_mul _ _).trans
    exact add_le_add ((totalDegree_monomial_le _ _).trans
      (Nat.le_of_lt_succ (degree_lt_cut (mt eligible_nonempty_iff.mpr h)))) (readout_degree p)

lemma eval_canonRow {q : σ → MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℝ} {x : σ → ℝ}
    (h : Stationary q v D t x) (p : MvPolynomial σ ℚ) (m : σ →₀ ℕ) :
    eval₂Hom (specialize t (t + (1 - t) * aeval x p)) x (canonRow q v D p m) = 0 := by
  let φ := specialize t (t + (1 - t) * aeval x p)
  have hq (i : σ) : eval₂Hom φ x (critical q v D i) = 0 := by
    simp only [φ, critical, map_add, map_mul, map_pow, map_sub, eval₂Hom_C,
      eval₂Hom_X', eval₂Hom_map_hom, specialize_comp_liftCoeff, specialize_T,
      map_one, apply_ite (specialize _ _), map_zero]
    exact h i
  have hp : eval₂Hom φ x (readout p) = 0 := by
    simp only [φ, readout, map_add, map_mul, map_sub, eval₂Hom_C, eval₂Hom_map_hom,
      specialize_comp_liftCoeff, specialize_T, specialize_Z, map_one, aeval_eq_eval₂Hom]
    ring
  unfold canonRow
  split
  · rw [map_sum]
    exact Finset.sum_eq_zero fun _ _ => by rw [map_mul, hq, mul_zero]
  · rw [map_mul, hp, mul_zero]

theorem canonDet_zero {q : σ → MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℝ} {x : σ → ℝ}
    (hD : ∀ i, (q i).totalDegree ≤ D) (h : Stationary q v D t x) (p : MvPolynomial σ ℚ) :
    specialize t (t + (1 - t) * aeval x p) (canonDet q v D p) = 0 := by
  rw [canonDet, RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun k => ∏ i, x i ^ k.val i, ?_, ?_⟩
  · intro h0
    have hz : (0 : σ →₀ ℕ) ∈ simplex σ (truncation D p) := by simp
    have he := congrFun h0 ⟨0, hz⟩
    simp at he
  · funext m
    have hd := canonRow_degree q v D p hD m.val (mem_simplex.mp m.property)
    have he := eval_canonRow h p m.val
    rw [eval₂Hom_eq_sum hd] at he
    exact he

def recoveryPoly (g : MvPolynomial σ ℚ) (v : σ) (p : MvPolynomial σ ℚ) : Polynomial ℚ :=
  (canonDet (gradient g) v (exponent g) p).trailingCoeff

theorem recoveryPoly_ne_zero (g : MvPolynomial σ ℚ) (v : σ) (p : MvPolynomial σ ℚ) :
    recoveryPoly g v p ≠ 0 :=
  Polynomial.trailingCoeff_nonzero_iff_nonzero.mpr (canonDet_ne_zero _ _ _ _)

/-- All readouts arise at a common point. The optimizing sequence and the
convergent subsequence are chosen before the readout polynomial. -/
theorem simultaneous_recovery (g : MvPolynomial σ ℚ) (v : σ)
    (hn : ∀ y : σ → ℝ, 0 ≤ aeval y g)
    (K : Set (σ → ℝ)) (hK : IsCompact K)
    (hint : ∀ y : σ → ℝ, aeval y g = 0 → K ∈ 𝓝 y)
    (u : σ → ℝ) (hu : aeval u g = 0)
    (hmax : ∀ y : σ → ℝ, aeval y g = 0 → y v ≤ u v) :
    ∃ x : σ → ℝ, aeval x g = 0 ∧ x v = u v ∧
      ∀ p : MvPolynomial σ ℚ, Polynomial.aeval (aeval x p) (recoveryPoly g v p) = 0 := by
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
  refine ⟨x, hx.1, hxv, fun p => ?_⟩
  let z := fun n => t n + (1 - t n) * aeval ((f ∘ φ) n) p
  have hz : Tendsto z atTop (𝓝 (aeval x p)) := by
    have hp := (continuous_value p).continuousAt.tendsto.comp hfx
    simpa [z] using ht.add (((tendsto_const_nhds (x := (1 : ℝ))).sub ht).mul hp)
  apply trailing_zero ht hz ht0
  filter_upwards [hyK] with n hn'
  have hloc := (hmin (φ n)).isLocalMin (mem_interior_iff_mem_nhds.mp hn')
  exact canonDet_zero (gradient_degree g) (stationary_of_isLocalMin hloc) p

end Elimination

open DiameterSystem Elimination

/-- The same real solution satisfies all of the rational univariate readouts. -/
theorem exists_diameter_recovery (n : ℕ) :
    ∃ x : Index n → ℝ, aeval x (penalty n) = 0 ∧ x none = M n ∧
      ∀ p : MvPolynomial (Index n) ℚ,
        Polynomial.aeval (aeval x p) (recoveryPoly (penalty n) none p) = 0 := by
  obtain ⟨z, hz, hb⟩ := exists_optimal_normalized n
  have hv : encode z none = M n := hz.2
  rw [← hv]
  apply simultaneous_recovery (penalty n) none penalty_nonneg
    (Metric.closedBall (0 : Index n → ℝ) (M n + 3)) (isCompact_closedBall _ _)
    zero_interior (encode z) (encode_zero hz.1 hb)
  intro y hy
  rw [hv]
  exact (le_abs_self _).trans (abs_value_le_M hy)

/-- A determinant formula free of choices of leading variables. -/
def canonicalValuePoly (n : ℕ) : Polynomial ℚ :=
  recoveryPoly (penalty n) none (X none)

theorem canonicalValuePoly_ne_zero (n : ℕ) : canonicalValuePoly n ≠ 0 :=
  recoveryPoly_ne_zero _ _ _

theorem canonicalValuePoly_aeval (n : ℕ) :
    Polynomial.aeval (M n) (canonicalValuePoly n) = 0 := by
  obtain ⟨x, _, hv, hp⟩ := exists_diameter_recovery n
  simpa only [canonicalValuePoly, aeval_X, hv] using hp (X none)

theorem canonicalValuePoly_eval₂ (n : ℕ) :
    (canonicalValuePoly n).eval₂ (algebraMap ℚ ℝ) (M n) = 0 := by
  rw [← Polynomial.aeval_def]
  exact canonicalValuePoly_aeval n

theorem exists_algebraic_optimal (n : ℕ) :
    ∃ z : Fin n → ℂ, Optimal z ∧ ∀ i, IsAlgebraic ℚ (z i).re ∧ IsAlgebraic ℚ (z i).im := by
  obtain ⟨x, hx, hv, hp⟩ := exists_diameter_recovery n
  have ha (j : Index n) : IsAlgebraic ℚ (x j) := by
    refine ⟨recoveryPoly (penalty n) none (X j), recoveryPoly_ne_zero _ _ _, ?_⟩
    simpa only [aeval_X] using hp (X j)
  refine ⟨points x, ⟨feasible_of_zero hx, ?_⟩, fun i =>
    ⟨ha (some (i, .inl false)), ha (some (i, .inl true))⟩⟩
  rw [← ((penalty_zero_iff x).mp hx).1, hv, abs_of_pos (M_pos n)]

end Erdos1045
