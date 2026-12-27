module

public import Diameter.Defs
public import Diameter.BoxModel

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real

variable {ι : Type*} [Fintype ι] {κ : Type*} [Fintype κ]

theorem energy_sum (K : κ → ι → ι → ℝ) (f : ι → ℝ) :
    energy (fun i j => ∑ l, K l i j) f = ∑ l, energy (K l) f := by
  simp only [energy, Finset.sum_mul]
  rw [Finset.sum_comm (f := fun l i => ∑ j, K l i j * f i * f j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]

theorem energy_rankOne (c : ℝ) (u f : ι → ℝ) :
    energy (fun i j => c * (u i * u j)) f = c * (∑ i, u i * f i) ^ 2 := by
  rw [pow_two, Finset.sum_mul]
  simp only [energy, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  ring

theorem energy_add_matrix (H K : ι → ι → ℝ) (f : ι → ℝ) :
    energy (fun i j => H i j + K i j) f = energy H f + energy K f := by
  simp only [energy, add_mul, Finset.sum_add_distrib]

theorem energy_cos (c : ℝ) (α f : ι → ℝ) :
    energy (fun i j => c * cos (α i - α j)) f =
      c * ((∑ i, cos (α i) * f i) ^ 2 + (∑ i, sin (α i) * f i) ^ 2) := by
  simp only [cos_sub, mul_add]
  exact (energy_add_matrix (fun i j => c * (cos (α i) * cos (α j)))
    (fun i j => c * (sin (α i) * sin (α j))) f).trans
    (congrArg₂ (· + ·) (energy_rankOne c (fun i => cos (α i)) f)
      (energy_rankOne c (fun i => sin (α i)) f))

variable {n : ℕ}

/-- Squared modulus of the normalized Fourier coefficient on the vertex grid. -/
def power (f : Fin n → ℝ) (l : ℕ) : ℝ :=
  ((∑ i, cos (wave n l i.val) * f i) ^ 2 +
    (∑ i, sin (wave n l i.val) * f i) ^ 2) / (n : ℝ) ^ 2

theorem power_nonneg (f : Fin n → ℝ) (l : ℕ) : 0 ≤ power f l := by
  unfold power
  positivity

theorem V_eq_sum (f : Fin n → ℝ) :
    V f = ∑ l : Fin n, gamma n l.val / 2 * power f l.val := by
  let K : Fin n → Fin n → Fin n → ℝ := fun l i j =>
    (gamma n l.val / 2 / (n : ℝ) ^ 2) *
      cos (wave n l.val i.val - wave n l.val j.val)
  have h : matrix n = fun i j => ∑ l, K l i j := by
    funext i j
    unfold matrix kernel
    rw [div_eq_mul_inv, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ => ?_
    dsimp only [K]
    rw [wave_sub]
    ring
  rw [V, h, energy_sum K]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [show energy (K l) f = _ from
    energy_cos (gamma n l.val / 2 / (n : ℝ) ^ 2) (fun i : Fin n => wave n l.val i.val) f]
  unfold power
  ring

theorem matrix_positive (n : ℕ) : Positive (matrix n) := by
  intro f
  change 0 ≤ V f
  rw [V_eq_sum]
  exact Finset.sum_nonneg fun i _ =>
    mul_nonneg (div_nonneg (gamma_nonneg _ _) (by norm_num)) (power_nonneg _ _)

theorem V_nonneg (f : Fin n → ℝ) : 0 ≤ V f := matrix_positive n f

theorem V_lower (f : Fin n → ℝ) (l : Fin n) :
    gamma n l.val / 2 * power f l.val ≤ V f := by
  rw [V_eq_sum]
  exact Finset.single_le_sum (f := fun i : Fin n => gamma n i.val / 2 * power f i.val)
    (fun i _ => mul_nonneg (div_nonneg (gamma_nonneg _ _) (by norm_num)) (power_nonneg _ _))
    (Finset.mem_univ l)

end Erdos1045.Box
