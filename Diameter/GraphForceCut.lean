module

public import Diameter.GraphForce
public import Diameter.ProjectionNonlinear
public import Diameter.ConeCut

/-! # The force estimate at both kinds of short contacts -/

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {r : ℝ}
  {ν : Fin (2*m) → Fin (2*m) → ℝ}

theorem force_cut (hn : 128 ≤ 2*m) (hf : Feasible z) (hi : Function.Injective z)
    (hd : deficit z ≤ edgeAngle z) (hr : RadiusBounds z) (hw : ∀ i, ‖ratio z 1 i‖ ≤ r)
    (he : Equilibrium z ν) (a b : Fin (2*m)) (hab : (b-a).val + 2 ≤ m) :
    ∃ Lx Ly, |Projection.cutSum ν a b| / (2*m : ℝ) ≤
        cutCost (edgeAngle z) (angularTotal z) (realSum z) (reciprocalSum z) (sineSum z) r Lx Ly ∧
      Lx ≤ 0.27 ∧ Ly ≤ 0.36 ∧ ((b-a).val + 2 = m → Lx ≤ 0.081 ∧ Ly ≤ 0.15) := by
  obtain ⟨Lx,Ly,h₁,hx,hy,hs⟩ := linear_cut hn hf hd hw a b hab
  have h₂ := nonlinear_cut hn hi hr (Projection.cutSign a b)
  have h₃ := Projection.cut_force_bound he hi (regular_injective _) norm_regular
    (linear_nonneg (by omega) hf) a b
  rw [Nat.cast_mul,Nat.cast_ofNat] at h₂
  have hn' : (128:ℝ) ≤ 2*m := by exact_mod_cast hn
  have hp : 0 < (2*m:ℝ) := by linarith
  have h₄ := div_le_div_of_nonneg_right h₃ hp.le
  rw [add_assoc,add_div] at h₄
  have h₅ : edgeAngle z / (2*m:ℝ) ≤ edgeAngle z / 128 :=
    div_le_div_of_nonneg_left (mul_nonneg (by positivity) (angular_nonneg _ _)) (by norm_num) hn'
  refine ⟨Lx,Ly,?_,hx,hy,hs⟩
  rw [cutCost,realSum]
  linarith only [h₁,h₂,h₄,h₅]

end Erdos1045.Cone
