module

public import Diameter.ConeTransfer
public import Diameter.ProjectionKernel

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Real Perimeter

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

def edgeImag (z : Fin n → ℂ) (i : Fin n) := (ratio z 1 i).im

theorem im_cost {x : ℂ} (hx : 0 < ‖x‖) : x.im ^ 2 / ‖x‖ ≤ 2 * (‖x‖ - x.re) := by
  rw [div_le_iff₀ hx]
  have he : ‖x‖ ^ 2 = x.re * x.re + x.im * x.im := by
    rw [Complex.sq_norm, Complex.normSq_apply]
  nlinarith only [he, sq_nonneg (‖x‖ - x.re)]

theorem edge_im_cost (hn : 2 ≤ n) (hi : Function.Injective z) :
    ∑ i, (edgeImag z i) ^ 2 / ‖ratio z 1 i‖ ≤ 2 * angular z 1 := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  rw [angular, Finset.mul_sum]
  exact sum_le_sum fun i _ => im_cost (ratio_pos hi hk i)

structure Kernel (n : ℕ) where
  matrix : Fin n → Fin n → ℝ
  bounds : Projection.KernelBounds matrix 0.37 (1.76 / 128)
  diagonal : ∀ i, matrix i i ≤ 11.4 / 128

def Kernel.cost (J : Kernel n) (z : Fin n → ℂ) : ℝ :=
  (n : ℝ) / 2 * Projection.form J.matrix (edgeImag z) (edgeImag z)

theorem Kernel.upper (J : Kernel n) (hn : 2 ≤ n) (hi : Function.Injective z) :
    J.cost z ≤ (0.37 + 11.4 * V z 1 1 / 128 + √(3.52 * V z 1 1 / 128)) * edgeAngle z := by
  have hk : 1 ∈ layers n := mem_layers.mpr ⟨by omega, by omega⟩
  have he : 0 ≤ V z 1 1 := V_nonneg hi one_pos (by omega) (by omega)
  have ht := J.bounds.edge (edgeImag z) (fun i => ‖ratio z 1 i‖) (by norm_num)
    (by norm_num) (by norm_num) J.diagonal (ratio_pos hi hk) (entropy_eq z hk).ge
  let L := 0.37 + 11.4 / 128 * V z 1 1 + √(2 * V z 1 1 * (1.76 / 128))
  have hL : 0 ≤ L := by unfold L; positivity
  calc
    J.cost z ≤ (n : ℝ) / 2 * (L * (2 * angular z 1)) :=
      mul_le_mul_of_nonneg_left (ht.trans (mul_le_mul_of_nonneg_left (edge_im_cost hn hi) hL))
        (by positivity)
    _ = _ := by
      unfold L edgeAngle
      rw [show 2 * V z 1 1 * (1.76 / 128) = 3.52 * V z 1 1 / 128 by ring]
      ring

theorem Kernel.projected (J : Kernel n) (hn : 2 ≤ n) (hi : Function.Injective z)
    (hJ : projectionCost z ≤ J.cost z + deficit z ^ 2 / (2 * (n : ℝ) ^ 2)) : Projected z :=
  hJ.trans (add_le_add (J.upper hn hi) le_rfl)

end Erdos1045.Cone
