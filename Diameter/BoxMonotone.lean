module

public import Diameter.Defs
public import Diameter.BoxFourier
public import Diameter.FourierBounds
import Diameter.BuildGroup0074

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real Spectral

/-- Discrete sinc, with the factor π/n left in. -/
def gridSinc (n k : ℕ) : ℝ := sine n k / k

theorem gridSinc_pos {n k : ℕ} (hk : 0 < k) (hn : k < n) : 0 < gridSinc n k :=
  div_pos (sine_pos hk hn) (by positivity)

theorem sine_pair (n k : ℕ) :
    sine n k * sine n (k + 2) = sine n (k + 1) ^ 2 - sine n 1 ^ 2 := by
  unfold sine
  have h₁ : π * k / (n : ℝ) =
      π * (↑(k + 1) : ℝ) / n - π * (↑(1 : ℕ) : ℝ) / n := by push_cast; ring
  have h₂ : π * (↑(k + 2) : ℝ) / n =
      π * (↑(k + 1) : ℝ) / n + π * (↑(1 : ℕ) : ℝ) / n := by push_cast; ring
  rw [h₁, h₂, sin_sub, sin_add]
  linear_combination
    sin (π * (↑(k + 1) : ℝ) / n) ^ 2 * sin_sq_add_cos_sq (π * (↑(1 : ℕ) : ℝ) / n) -
    sin (π * (↑(1 : ℕ) : ℝ) / n) ^ 2 * sin_sq_add_cos_sq (π * (↑(k + 1) : ℝ) / n)

theorem sine_le_mul {n k : ℕ} (hk : 0 < k) (hn : k < n) :
    sine n k ≤ (k : ℝ) * sine n 1 := by
  have h := u_slope (n := n) (i := 1) (by decide) hk hn
  have hp := sine_pos (n := n) (j := 1) (by decide) (by omega)
  rw [u, u, div_self hp.ne', Nat.cast_one, one_mul, mul_one, div_le_iff₀ hp] at h
  exact h

/-- Log concavity on the integer grid follows directly from the sine product
identity and the elementary comparison with the first chord. -/
theorem gridSinc_logConcave {n k : ℕ} (hk : 0 < k) (hn : k + 2 < n) :
    gridSinc n k * gridSinc n (k + 2) ≤ gridSinc n (k + 1) ^ 2 := by
  have h := pow_le_pow_left₀ (sine_pos (by omega : 0 < k + 1) (by omega : k + 1 < n)).le
    (sine_le_mul (by omega) (by omega)) 2
  unfold gridSinc
  rw [div_mul_div_comm, div_pow, div_le_div_iff₀ (by positivity) (by positivity), sine_pair]
  push_cast at h ⊢
  linarith

theorem gridSinc_ratio {n i j : ℕ} (hi : 0 < i) (hij : i ≤ j) (hj : j + 1 < n) :
    gridSinc n i / gridSinc n (i + 1) ≤ gridSinc n j / gridSinc n (j + 1) := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih =>
    apply (ih (by omega)).trans
    rw [div_le_div_iff₀ (gridSinc_pos (by omega) (by omega)) (gridSinc_pos (by omega) hj)]
    exact (gridSinc_logConcave (show 0 < j by omega) hj).trans_eq (pow_two _)

theorem g_gridSinc {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) :
    g n l = (sine n 1 ^ 2 / n) /
      (gridSinc n (l - 1) * gridSinc n (n - l - 1)) := by
  let _ : NeZero n := ⟨by omega⟩
  have hp : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have h₀ := sine_pos (n := n) (j := 1) (by decide) (by omega)
  have h₁ := sine_pos (n := n) (j := l + 1) (by omega) (by omega)
  have h₂ := sine_pos (n := n) (j := l - 1) (by omega) (by omega)
  have h₃ : 0 < (↑(l - 1) : ℝ) := by exact_mod_cast (show 0 < l - 1 by omega)
  have h₄ : 0 < (↑(n - l - 1) : ℝ) := by exact_mod_cast (show 0 < n - l - 1 by omega)
  rw [g, ite_eq_left ⟨hl, hn⟩, gridSinc, gridSinc, u, u,
    show sine n (n - l - 1) = sine n (l + 1) by
      rw [show n - l - 1 = n - (l + 1) by omega, sine_reflect (by omega)]]
  field_simp
  rw [Nat.cast_sub (by omega : 1 ≤ l), Nat.cast_sub (by omega : 1 ≤ n - l),
    Nat.cast_sub (by omega : l ≤ n), Nat.cast_one]

theorem g_step {n l : ℕ} (hl : 2 ≤ l) (hn : 2 * l + 1 ≤ n) :
    g n (l + 1) ≤ g n l := by
  have h := gridSinc_ratio (n := n) (i := l - 1) (j := n - l - 2)
    (by omega) (by omega) (by omega)
  rw [div_le_div_iff₀ (gridSinc_pos (by omega) (by omega))
      (gridSinc_pos (by omega) (by omega)),
    show l - 1 + 1 = l by omega, show n - l - 2 + 1 = n - l - 1 by omega,
    mul_comm (gridSinc n (n - l - 2))] at h
  rw [g_gridSinc (by omega : 2 ≤ l + 1) (by omega), g_gridSinc hl (by omega),
    show l + 1 - 1 = l by omega, show n - (l + 1) - 1 = n - l - 2 by omega]
  exact div_le_div_of_nonneg_left (by positivity)
    (mul_pos (gridSinc_pos (by omega) (by omega)) (gridSinc_pos (by omega) (by omega))) h

theorem g_antitone {n i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : 2 * j ≤ n) :
    g n j ≤ g n i := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j h ih => exact (g_step (by omega) (by omega)).trans (ih (by omega))

theorem g_middle {n i j : ℕ} (hi : 2 ≤ i) (hij : i ≤ j) (hj : j + i ≤ n) :
    g n j ≤ g n i := by
  let _ : NeZero n := ⟨by omega⟩
  by_cases h : 2 * j ≤ n
  · exact g_antitone hi hij h
  rw [← g_reflect (n := n) (l := j) (by omega)]
  exact g_antitone hi (by omega) (by omega)

theorem gamma_middle {m i j : ℕ} (hi : 2 ≤ i) (ho : Odd i) (hij : i ≤ j)
    (hj : j + i ≤ 2 * m) : gamma (2 * m) j ≤ gamma (2 * m) i := by
  by_cases h : active (2 * m) j
  · rw [gamma_eq_g h.1, gamma_eq_g ho]
    exact g_middle hi hij hj
  rw [gamma, ite_eq_right h]
  exact gamma_nonneg _ _

end Erdos1045.Box
