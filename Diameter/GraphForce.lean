module

public import Diameter.GraphEnergy

/-!
# Signed linear force bound for a short contact

The two prices are explicit Fourier sums of the sign list. Their sharper
estimates apply to a cut with one fewer positive sign than half the order.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Finset Perimeter Radial
open scoped Real

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ} {r : ℝ}

theorem linear_nonneg (hn : 2 ≤ 2*m) (hf : Feasible z) :
    0 ≤ ∑ i, Projection.linear z (regular (2*m)) i := by
  have hp : 0 < ((2*m:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
  have he := field_mean (n := 2*m) hn z
  rw [field_mean_eq] at he
  have h₁ : (1:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hd := deficit_nonneg hf
  rw [← zero_mul ((2*m:ℕ):ℝ),← le_div_iff₀ hp,he]
  exact div_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hd) (sq_nonneg _)

theorem linear_cut (hn : 128 ≤ 2*m) (hf : Feasible z) (hd : deficit z ≤ edgeAngle z)
    (hr : ∀ i, ‖ratio z 1 i‖ ≤ r) (a b : Fin (2*m)) (hab : (b-a).val + 2 ≤ m) :
    ∃ Lx Ly : ℝ, |∑ i, Projection.cutSign a b i * Projection.linear z (regular (2*m)) i| /
        (2*m : ℝ) ≤ edgeAngle z / (2*m : ℝ) +
        √(Lx * (∑ k ∈ layers (2*m), weight (2*m) k * realPart z k)) +
        √(2 * edgeAngle z * Ly * r) ∧
      Lx ≤ 0.27 ∧ Ly ≤ 0.36 ∧ ((b-a).val + 2 = m → Lx ≤ 0.081 ∧ Ly ≤ 0.15) := by
  obtain ⟨hx,hy⟩ := signs_general hn a b (by omega)
  refine ⟨Lx (signs a b),Ly (signs a b),?_,hx,hy,fun h => signs_special hn (by omega)⟩
  have hs := linear_price (variation z) (by omega) (abs_signs a b)
  rw [weighted_sum,real_energy,reHat_mean_norm,field_mean (by omega)] at hs
  have hn' : 0 < ((2*m:ℕ):ℝ) := by exact_mod_cast (show 0 < 2*m by omega)
  have h₁ : (1:ℝ) ≤ ((2*m:ℕ):ℝ) := by exact_mod_cast (show 1 ≤ 2*m by omega)
  have hh := deficit_nonneg hf
  have hv : 0 ≤ Ly (signs a b) :=
    price_nonneg (signs a b) (c := fun j => scale (2*m) j ^ 2) (fun _ => sq_nonneg _)
  have he : ((2*m:ℕ):ℝ) = 2*(m:ℝ) := by push_cast; rfl
  rw [← he]
  refine hs.trans (add_le_add (add_le_add ?_ le_rfl) (Real.sqrt_le_sqrt ?_))
  · rw [abs_of_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr h₁) hh) (sq_nonneg _))]
    refine le_trans ?_ (div_le_div_of_nonneg_right hd hn'.le)
    rw [div_le_div_iff₀ (by positivity) hn']
    linarith only [mul_nonneg hn'.le hh]
  · exact (mul_le_mul_of_nonneg_left (imag_energy (by omega) hr) hv).trans_eq (by ring)

end Erdos1045.Cone
