module

public import Diameter.PerimeterBudget
public import Diameter.OddSlots

/-!
# Uniform short-chord prices

For every order from 256 onward the same polynomial profile controls the sine
convolution. The first twelve layers are priced directly. A discrete potential
bounds the sum of all further contributions, uniformly in the receiving layer.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Finset OddCase

theorem uniform_prefix {n : ℕ} [NeZero n] (hn : 256 ≤ n) :
    ∃ β p : ℕ → ℝ, Prefix n (n/4) (shortWeight n (n/4) (fun _ ↦ 1.5)) β p ∧
      ∀ j ∈ Icc 1 (n/4),
      prefixCost n (n/4) β p j + shortCharge n (n/4) (fun _ ↦ 1.5) j ≤
        if j = 1 then 0.67 else 0.999 := by
  refine ⟨Uniform.beta n, Uniform.price n, Uniform.prefix_spec hn, fun j hj => ?_⟩
  obtain ⟨hj₁, hj₂⟩ := mem_Icc.mp hj
  exact Uniform.prefix_estimate hn hj₁ hj₂ (tail_slots hn hj₁ hj₂)

end Erdos1045.Perimeter
