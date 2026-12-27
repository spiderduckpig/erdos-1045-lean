module

public import Diameter.Defs
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.Algebra.MvPolynomial.CommRing
public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
public import Mathlib.Tactic

/-!
# An eliminant for a perturbed critical value

The outer variable of `Params` is the perturbation parameter T. The inner
variable Z records the coordinate of interest, rescaled to T + (1-T) xᵥ.
At T = 1, Z = 0 the coefficient matrix specializes to the identity.
At a stationary point, powers of the coordinates give a nonzero null vector.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Elimination

open MvPolynomial

abbrev Params := Polynomial (Polynomial ℚ)

def T : Params := Polynomial.X

def Z : Params := Polynomial.C Polynomial.X

def liftCoeff : ℚ →+* Params := Polynomial.C.comp Polynomial.C

def specialize (t z : ℝ) : Params →+* ℝ :=
  Polynomial.eval₂RingHom (Polynomial.aeval z).toRingHom t

@[simp] lemma specialize_T (t z : ℝ) : specialize t z T = t := by
  simp [specialize, T]

@[simp] lemma specialize_Z (t z : ℝ) : specialize t z Z = z := by
  simp [specialize, Z]

@[simp] lemma specialize_comp_liftCoeff (t z : ℝ) :
    (specialize t z).comp liftCoeff = algebraMap ℚ ℝ := by
  ext q
  simp [specialize, liftCoeff]

variable {σ : Type*} [Fintype σ]

/-- All monomials up to the specified total degree. -/
def simplex (σ : Type*) [Fintype σ] (N : ℕ) : Finset (σ →₀ ℕ) :=
  (Finsupp.finite_of_degree_le N).toFinset

@[simp] lemma mem_simplex {N : ℕ} {m : σ →₀ ℕ} :
    m ∈ simplex σ N ↔ m.degree ≤ N := by
  simp [simplex]

/-- Above the cut every monomial contains a D-th power. -/
def cut (σ : Type*) [Fintype σ] (D : ℕ) : ℕ :=
  Fintype.card σ * (D - 1) + 1

lemma degree_lt_cut {D : ℕ} {m : σ →₀ ℕ} (h : ¬∃ i, D ≤ m i) :
    m.degree < cut σ D := by
  rw [Finsupp.degree_eq_sum, cut, Nat.lt_succ_iff]
  have hi : ∀ i, m i ≤ D - 1 := by
    intro i
    have : ¬D ≤ m i := fun h' => h ⟨i, h'⟩
    omega
  simpa using Finset.sum_le_sum (s := Finset.univ) (fun i _ => hi i)

variable [DecidableEq σ]

/-- The partial derivatives of the perturbed objective. -/
def critical (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (i : σ) :
    MvPolynomial σ Params :=
  C (T ^ 2) * X i ^ D +
    C (1 - T) * (MvPolynomial.map liftCoeff (q i) - C (if v = i then T else 0))

/-- The equation imposing the selected value. -/
def coordinate (v : σ) : MvPolynomial σ Params :=
  C (T - Z) + C (1 - T) * X v

/-- Choose any present D-th power and use its stationary equation.
Monomials with all exponents below D use the value equation. -/
def row (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (m : σ →₀ ℕ) :
    MvPolynomial σ Params :=
  if h : ∃ i, D ≤ m i then
    monomial (m - Finsupp.single h.choose D) 1 * critical q v D h.choose
  else
    monomial m 1 * coordinate v

def coeffMatrix (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) :
    Matrix (simplex σ (cut σ D)) (simplex σ (cut σ D)) Params :=
  Matrix.of fun m k => (row q v D m.val).coeff k.val

def eliminant (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) : Params :=
  (coeffMatrix q v D).det

lemma row_at_one (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (m : σ →₀ ℕ) :
    MvPolynomial.map (specialize 1 0) (row q v D m) = monomial m 1 := by
  unfold row
  split
  next h =>
    have hle : Finsupp.single h.choose D ≤ m :=
      Finsupp.single_le_iff.mpr h.choose_spec
    simp only [critical, map_mul, map_add, map_monomial, map_one, map_C, map_pow,
      specialize_T, one_pow, one_mul, map_X, map_sub, sub_self, zero_mul,
      add_zero]
    rw [← monomial_add_single, tsub_add_cancel_of_le hle]
  next =>
    simp [coordinate]

theorem eliminant_at_one (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) :
    specialize 1 0 (eliminant q v D) = 1 := by
  have hm : (specialize 1 0).mapMatrix (coeffMatrix q v D) = 1 := by
    ext m k
    change specialize 1 0 ((row q v D m.val).coeff k.val) = _
    rw [← coeff_map, row_at_one, coeff_monomial, Matrix.one_apply]
    simp only [Subtype.val_inj]
  rw [eliminant, RingHom.map_det, hm, Matrix.det_one]

theorem eliminant_ne_zero (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) :
    eliminant q v D ≠ 0 := by
  intro h
  have h1 := eliminant_at_one q v D
  rw [h, map_zero] at h1
  exact zero_ne_one h1

omit [Fintype σ] in
lemma critical_degree (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ)
    (hD : ∀ i, (q i).totalDegree ≤ D) (i : σ) :
    (critical q v D i).totalDegree ≤ D := by
  unfold critical
  apply (totalDegree_add _ _).trans
  refine max_le ((totalDegree_mul _ _).trans ?_) ((totalDegree_mul _ _).trans ?_)
  · rw [totalDegree_C, totalDegree_X_pow, zero_add]
  · rw [totalDegree_C, zero_add]
    apply (totalDegree_sub_C_le _ _).trans
    exact (Finset.sup_mono (support_map_subset liftCoeff (q i))).trans (hD i)

omit [Fintype σ] [DecidableEq σ] in
lemma coordinate_degree (v : σ) : (coordinate v).totalDegree ≤ 1 := by
  unfold coordinate
  apply (totalDegree_add _ _).trans
  refine max_le (by rw [totalDegree_C]; exact Nat.zero_le 1) ((totalDegree_mul _ _).trans ?_)
  rw [totalDegree_C, totalDegree_X, zero_add]

lemma row_degree (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ)
    (hD : ∀ i, (q i).totalDegree ≤ D) (m : σ →₀ ℕ) (hm : m.degree ≤ cut σ D) :
    (row q v D m).totalDegree ≤ cut σ D := by
  unfold row
  split
  next h =>
    have hle : Finsupp.single h.choose D ≤ m :=
      Finsupp.single_le_iff.mpr h.choose_spec
    apply (totalDegree_mul _ _).trans
    apply (add_le_add (totalDegree_monomial_le _ _) (critical_degree q v D hD _)).trans
    change (m - Finsupp.single h.choose D).degree + D ≤ cut σ D
    simpa using (show (m - Finsupp.single h.choose D).degree +
      (Finsupp.single h.choose D).degree ≤ cut σ D from by
        rw [← map_add, tsub_add_cancel_of_le hle]
        exact hm)
  next h =>
    apply (totalDegree_mul _ _).trans
    apply (add_le_add (totalDegree_monomial_le _ _) (coordinate_degree v)).trans
    exact degree_lt_cut h

def Stationary (q : σ → MvPolynomial σ ℚ) (v : σ) (D : ℕ) (t : ℝ) (x : σ → ℝ) :
    Prop :=
  ∀ i, t ^ 2 * x i ^ D +
    (1 - t) * (aeval x (q i) - if v = i then t else 0) = 0

lemma eval_row {q : σ → MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℝ} {x : σ → ℝ}
    (h : Stationary q v D t x) (m : σ →₀ ℕ) :
    eval₂Hom (specialize t (t + (1 - t) * x v)) x (row q v D m) = 0 := by
  let φ := specialize t (t + (1 - t) * x v)
  have hq (i : σ) : eval₂Hom φ x (critical q v D i) = 0 := by
    simp only [φ, critical, map_add, map_mul, map_pow, map_sub, eval₂Hom_C,
      eval₂Hom_X', eval₂Hom_map_hom, specialize_comp_liftCoeff, specialize_T,
      map_one, apply_ite (specialize _ _), map_zero]
    exact h i
  have hv : eval₂Hom φ x (coordinate v) = 0 := by
    simp [coordinate, φ]
  unfold row
  split
  · rw [map_mul, hq, mul_zero]
  · rw [map_mul, hv, mul_zero]

omit [DecidableEq σ] in
lemma eval₂Hom_eq_sum {p : MvPolynomial σ Params} {N : ℕ} (hp : p.totalDegree ≤ N)
    (φ : Params →+* ℝ) (x : σ → ℝ) :
    eval₂Hom φ x p = ∑ k : simplex σ N, φ (p.coeff k.val) * ∏ i, x i ^ k.val i := by
  rw [coe_eval₂Hom, eval₂_eq', Finset.sum_coe_sort (simplex σ N)
    (fun k => φ (p.coeff k) * ∏ i, x i ^ k i)]
  apply Finset.sum_subset
  · intro k hk
    exact mem_simplex.mpr ((le_totalDegree hk).trans hp)
  · intro k _ hk
    rw [notMem_support_iff.mp hk, map_zero, zero_mul]

theorem eliminant_zero {q : σ → MvPolynomial σ ℚ} {v : σ} {D : ℕ} {t : ℝ} {x : σ → ℝ}
    (hD : ∀ i, (q i).totalDegree ≤ D) (h : Stationary q v D t x) :
    specialize t (t + (1 - t) * x v) (eliminant q v D) = 0 := by
  rw [eliminant, RingHom.map_det, ← Matrix.exists_mulVec_eq_zero_iff]
  refine ⟨fun k => ∏ i, x i ^ k.val i, ?_, ?_⟩
  · intro h0
    have hz : (0 : σ →₀ ℕ) ∈ simplex σ (cut σ D) := by simp
    have he := congrFun h0 ⟨0, hz⟩
    simp at he
  · funext m
    have hd := row_degree q v D hD m.val (mem_simplex.mp m.property)
    have he := eval_row h m.val
    rw [eval₂Hom_eq_sum hd] at he
    exact he

end Erdos1045.Elimination
