module

public import Diameter.ConvexSmallEdges

@[expose] public section

noncomputable section

namespace Erdos1045.Cone.SmallCaps

open Real Perimeter Finset
open scoped Fin.NatCast

variable {n k : ℕ} {i : Fin n} {q : Fin n → ℂ} {P Q s d F M : ℝ}

def lin (P Q : ℝ) (q : Fin n → ℂ) (j : Fin n) :=
  P * (q j).im - Q * (q j).re

private theorem circle (z : ℂ) (hz : ‖z‖ = 1) : z.re^2 + z.im^2 = 1 := by
  have he : ‖z‖^2 = 1 := by rw [hz, one_pow]
  rw [Complex.sq_norm, Complex.normSq_apply] at he
  linarith only [he]

private theorem full_bound (P Q : ℝ) (z : ℂ) (hz : ‖z‖ = 1) :
    Q*z.re - P*z.im ≤ √(P*P+Q*Q) := by
  apply Real.le_sqrt_of_sq_le
  have hc := congrArg (fun t : ℝ => (P^2+Q^2)*t) (circle z hz)
  linarith only [hc, sq_nonneg (P*z.re+Q*z.im)]

/-- A supporting line of the circle improves the bound on the outside arc. -/
private theorem outer_bound (z : ℂ) (hz : ‖z‖ = 1) {g : ℝ} (hs : 0 < sin g)
    (hp : 0 ≤ P) (hc : P*cos g ≤ Q*sin g) (hr : z.re ≤ cos g) :
    Q*z.re - P*z.im ≤ P*sin g + Q*cos g := by
  have hdot : 0 ≤ 1 - z.re*cos g + z.im*sin g := by
    linarith only [circle z hz, sin_sq_add_cos_sq g, sq_nonneg (z.re - cos g),
      sq_nonneg (z.im + sin g)]
  apply (mul_le_mul_iff_left₀ hs).mp
  linarith only [mul_nonneg (sub_nonneg.mpr hc) (sub_nonneg.mpr hr), mul_nonneg hp hdot,
    congrArg (fun t : ℝ => P*t) (sin_sq_add_cos_sq g)]

variable [NeZero n]

def value (i : Fin n) (k : ℕ) (s P Q F d : ℝ) (q : Fin n → ℂ) (j : Fin n) :=
  dirWeight i k s j * (lin P Q q j + F) + Q*d

theorem Edges.value_le (hq : Edges i k q) (hn : 16 ≤ n) (hk : k ∈ layers n)
    (hs : 0 ≤ s) (ht : 0 ≤ 1-s) (hp : 0 ≤ P) (hr : 0 ≤ Q)
    (hc : Ceiling P Q F s (1-s) d (sin (angle n (k-1))) (cos (angle n (k-1)))
      (sin (angle n (k+1))) (cos (angle n (k+1))) M) (j : Fin n) :
    value i k s P Q F d q j ≤ M := by
  unfold value lin dirWeight
  by_cases hj : j ∈ arc i k
  · rw [ite_eq_left hj]
    obtain ⟨hx,hy⟩ := hq.inner j hj
    have h₀ := (le_abs_self _).trans hy
    have h₁ := sub_le_sub (mul_le_mul_of_nonneg_left h₀ hp) (mul_le_mul_of_nonneg_left hx hr)
    linarith only [mul_le_mul_of_nonneg_left h₁ ht, hc.inner]
  · rw [ite_eq_right hj]
    rcases hc.outer with hm | ⟨hc',hm⟩
    · linarith only [hm, mul_le_mul_of_nonneg_left (full_bound P Q _ (hq.unit j)) hs]
    · have hk' := (mem_layers.mp hk).2
      have hsin : 0 < sin (angle n (k+1)) :=
        Spectral.sine_pos (by omega : 0 < k+1) (by omega : k+1 < n)
      have he := outer_bound _ (hq.unit j) hsin hp hc' (hq.outer j hj)
      linarith only [hm, mul_le_mul_of_nonneg_left he hs]

end Erdos1045.Cone.SmallCaps

