module

public import Diameter.Defs
public import Diameter.SecantCrossing
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Order.Interval.Finset.Fin

/-!
# The sector corrections in the quadratic comparison

Half-period variables are used directly. The two copies in the full-period
mean and the four copies in the chord energy are incorporated in the weights.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Finset Real

variable {m : ℕ}

/-- Twice the angular energy, when `W i j` is the sum of the two
reciprocal squared sines at separations `i-j` and `m-i+j`. -/
def energy (W : Fin m → Fin m → ℝ) (X : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Finset.Iio i, W i j * (X i - X j) ^ 2

variable [NeZero m]

def omega (n : ℝ) (X : Fin m → ℝ) (j : Fin m) : ℝ :=
  n / 2 * (X (j + 1) - X j)

/-- The three sector slacks, with their positive multipliers already applied.
`P` includes the reference first harmonic in the exclusion case. -/
def correction (n ρ k χ α : ℝ) (W : Fin m → Fin m → ℝ)
    (σ R T Q P : Fin m → ℝ) : ℝ :=
  (2 * (0.6 : ℝ) * n) * (∑ j, (ρ ^ 2 * T j ^ 2 - R j ^ 2)) +
  (k ^ 2 * energy W T - energy W R) +
  (2 * (0.4 : ℝ) / n) * (∑ j,
    (α ^ 2 * n ^ 2 / 0.4 * T j ^ 2 +
     χ ^ 2 / 0.03 * omega n R j ^ 2 +
     χ ^ 2 / 0.57 * P j ^ 2 -
     (Q j - σ j * omega n T j) ^ 2))

def gauge {N : ℕ} (x : Fin N → ℂ) (T : Fin m → ℝ) : ℝ :=
  ‖∑ i, x i‖ ^ 2 + 4 * (∑ j, T j) ^ 2

section Energy

omit [NeZero m]

variable {W : Fin m → Fin m → ℝ}

def WeightsNonneg (W : Fin m → Fin m → ℝ) : Prop :=
  ∀ i j, j < i → 0 ≤ W i j

theorem energy_nonneg (hW : WeightsNonneg W) (X : Fin m → ℝ) :
    0 ≤ energy W X :=
  sum_nonneg fun i _ ↦ sum_nonneg fun j hj ↦
    mul_nonneg (hW i j (mem_Iio.mp hj)) (sq_nonneg _)

private def cross (W : Fin m → Fin m → ℝ) (X Y : Fin m → ℝ) : ℝ :=
  ∑ i, ∑ j ∈ Iio i, W i j * |X i - X j| * |Y i - Y j|

private theorem cross_sq (hW : WeightsNonneg W) (X Y : Fin m → ℝ) :
    cross W X Y ^ 2 ≤ energy W X * energy W Y := by
  have hp (F : Fin m → ℝ) (i : Fin m) (j : Fin m) (hj : j ∈ Iio i) :
      0 ≤ W i j * (F i - F j) ^ 2 :=
    mul_nonneg (hW i j (mem_Iio.mp hj)) (sq_nonneg _)
  unfold cross energy
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ ↦ sum_nonneg (hp X i)) (fun i _ ↦ sum_nonneg (hp Y i))
  intro i _
  apply sum_sq_le_sum_mul_sum_of_sq_le_mul _ (hp X i) (hp Y i)
  intro j _
  rw [mul_pow, mul_pow, sq_abs, sq_abs]
  exact le_of_eq (by ring)

/-- A bound for a weighted graph energy from a two-site secant inequality.
The error term is allowed to vanish. -/
theorem energy_of_pair_bound (hW : WeightsNonneg W) {X Y Z : Fin m → ℝ}
    {a b d : ℝ} (ha : 0 ≤ a) (hd : 0 ≤ d)
    (hbd : b ^ 2 * energy W Y ≤ d ^ 2 * energy W X)
    (hp : ∀ i j, j < i →
      |Z i - Z j| ≤ a * |X i - X j| + b * |Y i - Y j|) :
    energy W Z ≤ (a + d) ^ 2 * energy W X := by
  have hx := energy_nonneg hW X
  have hcross : b * cross W X Y ≤ d * energy W X := by
    have hs : (b * cross W X Y) ^ 2 ≤ (d * energy W X) ^ 2 := by
      rw [mul_pow, mul_pow]
      exact (mul_le_mul_of_nonneg_left (cross_sq hW X Y) (sq_nonneg b)).trans
        (by linarith only [mul_le_mul_of_nonneg_left hbd hx])
    exact (le_abs_self _).trans ((sq_le_sq.mp hs).trans_eq (abs_of_nonneg (mul_nonneg hd hx)))
  have h1 : energy W Z ≤ a ^ 2 * energy W X + 2 * a * b * cross W X Y +
      b ^ 2 * energy W Y := by
    unfold energy cross
    simp_rw [Finset.mul_sum, ← sum_add_distrib]
    refine sum_le_sum fun i _ ↦ sum_le_sum fun j hj ↦ ?_
    have hij := mem_Iio.mp hj
    have he := sq_le_sq.mpr ((hp i j hij).trans (le_abs_self _))
    apply (mul_le_mul_of_nonneg_left he (hW i j hij)).trans_eq
    rw [add_sq, mul_pow, mul_pow, sq_abs, sq_abs]
    ring
  linarith only [h1, hbd, mul_le_mul_of_nonneg_left hcross ha]

/-- The radial energy bound includes the variation of the reference.
`u` bounds the maximum absolute change of sine. -/
theorem radial_energy (hW : WeightsNonneg W) {θ θ₀ : Fin m → ℝ}
    {τ u d : ℝ} (ht : τ < π / 2) (ht0 : 0 ≤ τ) (hd : 0 ≤ d)
    (hθ : ∀ i, |θ i| ≤ τ) (hθ₀ : ∀ i, |θ₀ i| ≤ τ)
    (hu : ∀ i, |sin (θ i) - sin (θ₀ i)| ≤ u)
    (hbd : (u / cos τ ^ 3) ^ 2 * energy W (fun i ↦ sin (θ₀ i)) ≤
      d ^ 2 * energy W (fun i ↦ sin (θ i) - sin (θ₀ i))) :
    energy W (fun i ↦ cos (θ₀ i) - cos (θ i)) ≤
      (tan τ + d) ^ 2 * energy W (fun i ↦ sin (θ i) - sin (θ₀ i)) :=
  energy_of_pair_bound hW (tan_nonneg_of_nonneg_of_le_pi_div_two ht0 ht.le) hd hbd
    (fun i j _ ↦ pair_radial ht (hθ i) (hθ j) (hθ₀ i) (hθ₀ j) (hu i) (hu j))

end Energy

variable {n ρ k χ α : ℝ} {W : Fin m → Fin m → ℝ} {σ R T Q P : Fin m → ℝ}

theorem cyclic_sq (T : Fin m → ℝ) :
    ∑ i, ((T i ^ 2 + T (i + 1) ^ 2) / 2) = ∑ i, T i ^ 2 := by
  have hsum : (∑ i, T (i + 1) ^ 2) = ∑ i, T i ^ 2 :=
    Equiv.sum_comp (Equiv.addRight 1) (fun i ↦ T i ^ 2)
  simp_rw [div_eq_mul_inv, ← sum_mul]
  rw [sum_add_distrib, hsum]
  ring

/-- Aggregate the pointwise sector bounds with exactly the multipliers
of the matrix, including the normalization of the radial energy. -/
theorem correction_nonneg (hn : 0 < n)
    (hRT : ∀ i, R i ^ 2 ≤ ρ ^ 2 * T i ^ 2)
    (hE : energy W R ≤ k ^ 2 * energy W T)
    (hQ : ∀ i, (Q i - σ i * omega n T i) ^ 2 ≤
      α ^ 2 * n ^ 2 / 0.4 * ((T i ^ 2 + T (i + 1) ^ 2) / 2) +
      χ ^ 2 / 0.03 * omega n R i ^ 2 + χ ^ 2 / 0.57 * P i ^ 2) :
    0 ≤ correction n ρ k χ α W σ R T Q P := by
  unfold correction
  apply add_nonneg
  · exact add_nonneg (mul_nonneg (by positivity)
      (sum_nonneg fun i _ ↦ sub_nonneg.mpr (hRT i))) (sub_nonneg.mpr hE)
  apply mul_nonneg (by positivity)
  have h := sum_le_sum (s := univ) fun i _ ↦ hQ i
  rw [sum_sub_distrib, sub_nonneg]
  simp only [sum_add_distrib, ← mul_sum] at h ⊢
  rw [cyclic_sq] at h
  exact h

omit [NeZero m] in
theorem gauge_eq_zero {N : ℕ} {x : Fin N → ℂ}
    (hx : ∑ i, x i = 0) (ht : ∑ j, T j = 0) : gauge x T = 0 := by
  simp [gauge, hx, ht]

end Erdos1045.Secant
