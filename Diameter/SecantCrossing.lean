module

public import Diameter.Defs
public import Diameter.SecantAngles
public import Mathlib.Tactic.LinearCombination
import Diameter.BuildAfterStationarySineCheck

/-!
# Crossing-angle constraint

Two real projections of the exact crossing equation determine the radial
increment. Eliminating the free intermediate angle before squaring gives a
bound with three independent weights.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Secant

open Real

/-- The midpoint-frame equations for the difference of the two crossings.
Here `P` is the full tangential coordinate when the reference crossing is
the auxiliary unit midpoint. -/
structure Projection (n ε C σ R R' T T' Q P η η₀ : ℝ) : Prop where
  re : 2 * (cos η - cos η₀) =
    -C * (R + R') - ε * (n / 2 * (T' - T)) + σ * ε * Q
  im : 2 * (sin η - sin η₀) =
    C * (T + T') - ε * (n / 2 * (R' - R)) + σ * ε * P

variable {n ε C σ R R' T T' Q P η η₀ a b e α χ : ℝ}

/-- Exact elimination of the crossing-angle increment. -/
theorem Projection.identity (H : Projection n ε C σ R R' T T' Q P η η₀)
    (hε : 0 < ε) (hs : σ ^ 2 = 1) (ha : R = a * T) (hb : R' = b * T')
    (he : cos η₀ - cos η = e * (sin η - sin η₀)) :
    Q - σ * (n / 2 * (T' - T)) =
      σ * ((C / ε * (a - e)) * T + (C / ε * (b - e)) * T') +
      σ * e * (n / 2 * (R' - R)) - e * P := by
  have hh : σ * ε * (Q + e * P) =
      C * ((a - e) * T + (b - e) * T') + ε * (n / 2 * (T' - T)) +
        e * ε * (n / 2 * (R' - R)) := by
    linear_combination -H.re - e * H.im - 2 * he + C * ha + C * hb
  calc
    _ = σ / ε * (σ * ε * (Q + e * P)) - e * P - σ * (n / 2 * (T' - T)) := by
      rw [show σ / ε * (σ * ε * (Q + e * P)) = σ ^ 2 * (Q + e * P) by
        field_simp, hs]
      ring
    _ = _ := by rw [hh]; field_simp; ring

/-- The three positive weights sum exactly to one. -/
theorem weighted_three (x y z : ℝ) :
    (x + y - z) ^ 2 ≤ x ^ 2 / 0.4 + y ^ 2 / 0.03 + z ^ 2 / 0.57 := by
  norm_num
  linarith only [sq_nonneg (3 * x - 40 * y), sq_nonneg (57 * x + 40 * z),
    sq_nonneg (57 * y + 3 * z)]

private theorem sq_coeff {x y : ℝ} (h : |x| ≤ y) (z : ℝ) : (x * z) ^ 2 ≤ y ^ 2 * z ^ 2 := by
  rw [mul_pow]
  exact mul_le_mul_of_nonneg_right (sq_le_sq.mpr (h.trans (le_abs_self _))) (sq_nonneg _)

/-- A single-slot bound, before using invariance under a cyclic shift. -/
theorem crossing_sq {A B U V : ℝ}
    (hs : σ ^ 2 = 1) (hA : |A| ≤ α * n / 2) (hB : |B| ≤ α * n / 2)
    (he : |e| ≤ χ)
    (hid : Q - σ * U = σ * (A * T + B * T') + σ * e * V - e * P) :
    (Q - σ * U) ^ 2 ≤
      α ^ 2 * n ^ 2 / 0.4 * ((T ^ 2 + T' ^ 2) / 2) +
      χ ^ 2 / 0.03 * V ^ 2 + χ ^ 2 / 0.57 * P ^ 2 := by
  have hfirst : (σ * (A * T + B * T')) ^ 2 ≤ α ^ 2 * n ^ 2 * ((T ^ 2 + T' ^ 2) / 2) := by
    rw [mul_pow, hs, one_mul]
    linarith only [sq_nonneg (A * T - B * T'), sq_coeff hA T, sq_coeff hB T']
  have hsecond : (σ * e * V) ^ 2 ≤ χ ^ 2 * V ^ 2 := by
    rw [mul_assoc, mul_pow, hs, one_mul]
    exact sq_coeff he V
  rw [hid]
  refine (weighted_three _ _ _).trans ?_
  norm_num
  linarith only [hfirst, hsecond, sq_coeff he P]

def slopeCap (τ δ a₀ : ℝ) : ℝ := (τ + δ + 2 * a₀) / 2

def crossingCoeff (n ε C δ a₀ χ : ℝ) : ℝ :=
  C * (δ + a₀) * (1 + χ ^ 2) / (n * ε)

variable {τ δ a₀ θ φ θ₀ φ₀ : ℝ}

private theorem coeff_le (hn : 0 < n) (hε : 0 < ε) (hC : 0 ≤ C)
    (h : |a - e| ≤ (1 + χ ^ 2) * ((δ + a₀) / 2)) :
    |C / ε * (a - e)| ≤ crossingCoeff n ε C δ a₀ χ * n / 2 := by
  rw [abs_mul, abs_of_nonneg (div_nonneg hC hε.le)]
  apply (mul_le_mul_of_nonneg_left h (div_nonneg hC hε.le)).trans_eq
  unfold crossingCoeff
  field_simp

theorem Projection.sq (H : Projection n ε C σ R R' T T' Q P η η₀)
    (hn : 0 < n) (hε : 0 < ε) (hC : 0 ≤ C) (hs : σ ^ 2 = 1)
    (ht : slopeCap τ δ a₀ < π / 2)
    (hθ : |θ| ≤ τ) (hφ : |φ| ≤ τ) (hθ₀ : |θ₀| ≤ a₀) (hφ₀ : |φ₀| ≤ a₀)
    (hdθ : |θ - η| ≤ δ) (hdφ : |φ - η| ≤ δ)
    (hdθ₀ : |θ₀ - η₀| ≤ a₀) (hdφ₀ : |φ₀ - η₀| ≤ a₀)
    (hR : R = cos θ₀ - cos θ) (hR' : R' = cos φ₀ - cos φ)
    (hT : T = sin θ - sin θ₀) (hT' : T' = sin φ - sin φ₀) :
    let χ := tan (slopeCap τ δ a₀)
    let α := crossingCoeff n ε C δ a₀ χ
    (Q - σ * (n / 2 * (T' - T))) ^ 2 ≤
      α ^ 2 * n ^ 2 / 0.4 * ((T ^ 2 + T' ^ 2) / 2) +
      χ ^ 2 / 0.03 * (n / 2 * (R' - R)) ^ 2 + χ ^ 2 / 0.57 * P ^ 2 := by
  have ha₀ := (abs_nonneg _).trans hθ₀
  have hδ := (abs_nonneg _).trans hdθ
  have hcap : (τ + a₀) / 2 ≤ slopeCap τ δ a₀ := by
    unfold slopeCap
    linarith only [ha₀, hδ]
  have hη : |η| ≤ τ + δ := by
    rw [show η = θ + -(θ - η) by ring]
    exact (abs_add_le _ _).trans (add_le_add hθ (by rw [abs_neg]; exact hdθ))
  have hη₀ : |η₀| ≤ 2 * a₀ := by
    rw [show η₀ = θ₀ + -(θ₀ - η₀) by ring, two_mul]
    exact (abs_add_le _ _).trans (add_le_add hθ₀ (by rw [abs_neg]; exact hdθ₀))
  have ma := (half_sum_bound hθ hθ₀).trans hcap
  have mb := (half_sum_bound hφ hφ₀).trans hcap
  have me : |(η + η₀) / 2| ≤ slopeCap τ δ a₀ := half_sum_bound hη hη₀
  have ha := coeff_le hn hε hC (crossing_slope ht ma me hdθ hdθ₀)
  have hb := coeff_le hn hε hC (crossing_slope ht mb me hdφ hdφ₀)
  exact crossing_sq hs ha hb (tan_bound ht me) (H.identity hε hs
    (by rw [hR, hT]; exact cos_loss_eq_mean ht ma)
    (by rw [hR', hT']; exact cos_loss_eq_mean ht mb)
    (cos_loss_eq_mean ht me))

end Erdos1045.Secant
