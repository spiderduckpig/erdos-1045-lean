module

public import Diameter.SaturationSineChart
import Diameter.BuildAfterStationaryCenter

/-!
# Cycle vertices of a sine chart
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Thrackle Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

def V (j : ℕ) : Fin n := d.σ (d.J (j % d.h) : Fin n)

theorem V_mod (j : ℕ) : d.V (j % d.h) = d.V j := by
  simp only [V,Nat.mod_mod]

theorem V_period (j : ℕ) : d.V (j + d.h) = d.V j := by
  simp only [V,Nat.add_mod_right]

theorem V_mem_core (j : ℕ) : d.V j ∈ core (diameterGraph z) := by
  have hj : j % d.h < d.h := Nat.mod_lt _ (by have := d.h_min; omega)
  exact (d.is_core _ (d.J_lt_n hj)).mpr ⟨_,hj,rfl⟩

theorem V_eq (j : ℕ) :
    (z (d.V j) - d.origin) / d.scale = d.P (j % d.h) :=
  d.site_start _ (Nat.mod_lt _ (by have := d.h_min; omega))

theorem V_normalized {j : ℕ} (hj : j ≤ d.h) :
    (z (d.V j) - d.origin) / d.scale = d.P j := by
  rw [d.V_eq]
  rcases hj.eq_or_lt with h | h
  · rw [h,Nat.mod_self,d.P_end]
  rw [Nat.mod_eq_of_lt h]

theorem V_adj (j : ℕ) : (diameterGraph z).Adj (d.V j) (d.V (j+1)) := by
  suffices h : ∀ k, k < d.h → (diameterGraph z).Adj (d.V k) (d.V (k+1)) by
    have hk := h (j % d.h) (Nat.mod_lt _ (by have := d.h_min; omega))
    rwa [d.V_mod,← d.V_mod (j % d.h + 1),Nat.mod_add_mod,d.V_mod] at hk
  intro k hk
  have h : ‖(z (d.V (k+1)) - d.origin) / d.scale -
      (z (d.V k) - d.origin) / d.scale‖ = 1 := by
    rw [d.V_normalized hk,d.V_normalized hk.le,d.cycle_step k hk,norm_mul,norm_pow,
      norm_neg,norm_one,one_pow,d.norm_u,one_mul]
  rw [← sub_div,sub_sub_sub_cancel_right,norm_div,d.scale_norm,norm_sub_rev] at h
  change ‖z (d.V k) - z (d.V (k+1))‖ = 2
  linarith

end Erdos1045.Sine.Chart
