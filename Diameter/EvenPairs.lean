module

public import Diameter.Defs
public import Diameter.EvenGrid
public import Diameter.TailPairs

/-!
# The normalized product as a sum over unordered chord ratios
-/

@[expose] public section

noncomputable section

namespace Erdos1045.EvenTrial

open Finset Spectral

variable {n : ℕ} [NeZero n]

theorem log_ratios (z : ZMod n → ℂ) (hz : Function.Injective z) :
    (∑ p : Tail.Pair n, 2 * Real.log ‖Tail.ratios z p‖) =
      Real.log (Δ (z ∘ ZMod.finEquiv n) / (n : ℝ) ^ n) := by
  rw [← mul_sum, Tail.sum_ratios z (fun x => Real.log ‖x‖) (by simp),
    mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  exact log_chords z hz

theorem log_ratios_optimal (z : ZMod n → ℂ) (hz : Optimal (z ∘ ZMod.finEquiv n)) :
    (∑ p : Tail.Pair n, 2 * Real.log ‖Tail.ratios z p‖) =
      Real.log (M n / (n : ℝ) ^ n) := by
  have hi : Function.Injective z := by
    intro a b
    obtain ⟨i, rfl⟩ := (ZMod.finEquiv n).surjective a
    obtain ⟨j, rfl⟩ := (ZMod.finEquiv n).surjective b
    exact fun h => congrArg _ (hz.injective h)
  rw [log_ratios z hi, hz.2]

end Erdos1045.EvenTrial
