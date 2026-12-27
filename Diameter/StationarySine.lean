module

public import Diameter.SaturationSineChords
import Diameter.BuildAfterSecantPrices24

/-! # A closed reference in the sine coordinates -/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open scoped Real
open Fin.NatCast

/-- An ordered closed reference in contact angle coordinates. The sites
are recovered from the original list by a permutation and a similarity. -/
structure Seed {n : ℕ} [NeZero n] (z : Fin n → ℂ) (c : List ℕ) where
  t : ℕ → ℝ
  P : ℕ → ℂ
  σ : Equiv.Perm (Fin n)
  scale : ℂ
  origin : ℂ
  reflect : Bool
  scale_norm : ‖scale‖ = 2
  t_zero : t 0 = 0
  t_step : ∀ k, k < n → t k < t (k+1)
  t_period : ∀ k, t (k+n) = t k + π
  P_zero : P 0 = 0
  P_end : P c.length = P 0
  P_step : ∀ j, j < c.length →
    P (j+1) = P j + (-1:ℂ)^j * Sine.ray (t ((c.take j).sum))
  slots : ∀ j k, j < c.length → (c.take j).sum ≤ k → k < (c.take (j+1)).sum →
    ((if reflect then (starRingEnd ℂ) (z (σ (k : Fin n))) else z (σ (k : Fin n))) - origin) / scale =
    P (j+1) - (-1:ℂ)^j * Sine.ray (t k)

namespace Seed

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {c : List ℕ} (d : Seed z c)

theorem t_end : d.t n = π := by simpa only [d.t_zero,zero_add] using d.t_period 0

theorem closure : ∑ j ∈ Finset.range c.length,
    (-1:ℂ)^j * Sine.ray (d.t ((c.take j).sum)) = 0 := by
  have step (j : ℕ) (hj : j ∈ Finset.range c.length) :
      (-1:ℂ)^j * Sine.ray (d.t ((c.take j).sum)) = d.P (j+1) - d.P j := by
    rw [d.P_step j (Finset.mem_range.mp hj), add_sub_cancel_left]
  rw [Finset.sum_congr rfl step, Finset.sum_range_sub, d.P_end, sub_self]

end Seed
end Erdos1045.Sine
