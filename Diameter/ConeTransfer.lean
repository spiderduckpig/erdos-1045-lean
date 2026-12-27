module

public import Diameter.ConeLayers

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {W : ℕ → ℝ} {w q q' : ℝ}

def charges (n : ℕ) (q q' : ℝ) (k : ℕ) : ℝ :=
  weight n k * (if k = 1 then q else q')

theorem sum_charges (hn : 3 ≤ n) (z : Fin n → ℂ) (q q' : ℝ) :
    ∑ k ∈ layers n, charges n q q' k * V z 1 k =
      q * V z 1 1 + q' * (totalEntropy z - V z 1 1) := by
  have hm : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  rw [← add_sum_erase _ _ hm]
  have he : ∑ k ∈ (layers n).erase 1, charges n q q' k * V z 1 k =
      q' * (∑ k ∈ (layers n).erase 1, weight n k * V z 1 k) := by
    rw [Finset.mul_sum]
    refine sum_congr rfl fun k hk => ?_
    rw [charges, ite_eq_right (mem_erase.mp hk).1]
    ring
  rw [he, erase_first hn (V z 1), charges, ite_eq_left rfl, totalEntropy,
    show weight n 1 = 1 from ite_eq_right (by omega), one_mul]

theorem Routing.angular_transfer {ι : Type*} [Fintype ι]
    (g : Routing n W (charges n q q') ι) (hn : 128 ≤ n)
    (hw : ∑ k ∈ layers n, W k ≤ w) (hw' : 0 ≤ w)
    (ho : BoundaryOrder z) (hi : Function.Injective z) :
    2 * (∑ k ∈ layers n, W k * angular z k) ≤
      w / 64 * edgeAngle z + 2 * q * V z 1 1 + 2 * q' * (totalEntropy z - V z 1 1) := by
  have he : ∑ k ∈ layers n, W k * angular z k =
      ∑ k ∈ layers n, W k * (Y z 1 k + deficit z / n) :=
    sum_congr rfl fun k hk => by rw [angular_eq z hk]
  have ht := g.transfer ho hi (deficit z / n)
  have hm : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  rw [← angular_eq z hm, sum_charges (by omega) z q q'] at ht
  have hn' : 128 ≤ (n : ℝ) := by exact_mod_cast hn
  have ha := angular_nonneg z 1
  rw [he, edgeAngle]
  linarith only [ht, mul_le_mul_of_nonneg_right hw ha,
    mul_le_mul_of_nonneg_right hn' (mul_nonneg hw' ha)]

/-- Transfer of the angular prices, retaining separate entropy charges
for first and subsequent layers. -/
def Transfer (z : Fin n → ℂ) (W : ℕ → ℝ) (w q q' : ℝ) : Prop :=
  2 * (∑ k ∈ layers n, weighted n W k * angular z k) ≤
    w / 64 * edgeAngle z + 2 * q * V z 1 1 + 2 * q' * (totalEntropy z - V z 1 1)

/-- Non-edge signed energy compared with the edge kernel. -/
def Projected (z : Fin n → ℂ) : Prop :=
  projectionCost z ≤
    (0.37 + 11.4 * V z 1 1 / 128 + √(3.52 * V z 1 1 / 128)) * edgeAngle z +
    deficit z ^ 2 / (2 * (n : ℝ) ^ 2)

theorem trade_of_layers {τ : ℝ} (hn : 3 ≤ n) (hi : Function.Injective z)
    (hp : Projected z) (hs : SectorBounds z τ W) (hw : W 1 = 1) (ht : Transfer z W w q q') :
    Trade n (deficit z) (edgeAngle z) (V z 1 1) (totalEntropy z) (angularTotal z)
      w (2 - 2 * q) (τ - 2 * q') := by
  unfold Trade coeff
  unfold Projected at hp
  unfold Transfer at ht
  linarith only [hp, ht, hs.sum hn hi hw]

end Erdos1045.Cone
