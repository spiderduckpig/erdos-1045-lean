module

public import Diameter.ConvexDirectionWeights

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Perimeter Finset
open scoped Fin.NatCast

variable {n k : ℕ} [NeZero n] {i : Fin n} {q : Fin n → ℂ}
  {b p s e x α : ℝ}

theorem ArcFrame.value_zero (hq : ArcFrame i k q) (hk : k ≤ n)
    (hs : (n : ℝ)*s = k) (e b : ℝ) : ∑ j, dirValue i k s e b q j = 0 := by
  unfold dirValue
  simp_rw [mul_add (dirWeight i k s _)]
  rw [sum_add_distrib, sum_add_distrib, dirWeight_sum, ← sum_mul, hq.inner_im,
    hq.total_im, dirWeight_zero i hk hs, sum_const, card_univ, Fintype.card_fin,
    nsmul_eq_mul, ← hs]
  ring

omit [NeZero n] in
private theorem shift_sq (g : Fin n → ℝ) (A : Finset (Fin n)) (e : ℝ) :
    ∑ j ∈ A, (g j + e)^2 =
    (∑ j ∈ A, g j ^ 2) + 2 * e * (∑ j ∈ A, g j) + A.card * e^2 := by
  simp_rw [show ∀ j, (g j + e)^2 = g j^2 + 2*e*g j + e^2 from fun j => by ring]
  rw [sum_add_distrib, sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul]

/-- Exact centered variance including the second harmonic of the k-step arc. -/
theorem ArcFrame.variance (hq : ArcFrame i k q) (hk : k ≤ n)
    (hs : (n : ℝ)*s = k) (x b p : ℝ) :
    ∑ j, dirValue i k s (capE s x p) b q j ^ 2 =
      k * capV s x (capW n k 1) (capW n k 2) b p := by
  let e := capE s x p
  let c := s * capW n k 1 * sin b
  have hsq (j : Fin n) : dirValue i k s e b q j ^ 2 =
      dirWeight i k s j ^ 2 * (component b q j + e)^2 +
        2*c*dirValue i k s e b q j - c^2 := by
    unfold dirValue c
    ring
  change ∑ j, dirValue i k s e b q j ^ 2 = _
  simp_rw [hsq]
  rw [sum_sub_distrib, sum_add_distrib, ← mul_sum, hq.value_zero hk hs, sum_const,
    card_univ, Fintype.card_fin, nsmul_eq_mul, dirWeight_sum_sq i k s
      (fun j => (component b q j + e)^2), shift_sq, shift_sq, hq.total_im, hq.inner_im,
    hq.total_im_sq, hq.inner_im_sq hk, card_univ, Fintype.card_fin, arc_card i hk,
    ← hs]
  unfold capV
  change _ = n * s * ((1 - s) * (1 / 2 + e ^ 2) -
    cos (2*b) * (1-2*s) * capW n k 2 / 2 -
    2*sin b*e*(1-2*s)*capW n k 1 - s*(capW n k 1)^2*sin b^2)
  unfold c
  ring

theorem ArcFrame.value_upper (hq : ArcFrame i k q) (hk : k ∈ layers n)
    (hs : s = k / (n : ℝ)) (hs₀ : 0 ≤ s) (hs₁ : s ≤ 1/2)
    (hb : 0 < b) (hbπ : b < π/2) (hp : 0 < p) (hx : 0 < x) (j : Fin n) :
    dirValue i k s (capE s x p) b q j ≤ capG s x (capW n k 1) b p := by
  unfold dirValue capG
  apply add_le_add_left
  by_cases hj : j ∈ arc i k
  · rw [dirWeight, ite_eq_left hj]
    refine le_trans ?_ (le_max_left _ _)
    apply mul_le_mul_of_nonneg_left _ (by linarith only [hs₁])
    have he : π*s = angle n k := by rw [hs, angle]; ring
    rw [he]
    exact add_le_add_left (hq.component_upper hk hb hbπ hj) _
  · rw [dirWeight, ite_eq_right hj]
    refine le_trans ?_ (le_max_right _ _)
    have he : 0 ≤ capE s x p :=
      div_nonneg (mul_nonneg (mul_pos hp hx).le (by linarith only [hs₁])) zero_le_two
    have h₁ : -1 ≤ component b q j + capE s x p :=
      (hq.component_lower b j).trans (le_add_of_nonneg_right he)
    linarith only [mul_le_mul_of_nonneg_left h₁ hs₀]

end Erdos1045.Cone

