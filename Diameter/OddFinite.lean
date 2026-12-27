module

public import Diameter.Defs
public import Diameter.OddBridge
public import Diameter.OddBridgeEven
public import Diameter.OddGridData
public import Diameter.OddGridSound

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter Spectral
open scoped Real

/-- A common certificate for the odd maximum and the strengthened even estimate. -/
def QuarterPrices (n : ℕ) (a : ℝ) : Prop :=
  0 ≤ a ∧ ∃ β p : ℕ → ℝ,
    Prefix n (n/4) (shortWeight n (n/4) (fun _ ↦ a)) β p ∧
    ∀ j ∈ Icc 1 (n/4),
      let x := prefixCost n (n/4) β p j + shortCharge n (n/4) (fun _ ↦ a) j
      x < 1 ∧ (Even n → j = 1 → x ≤ 0.67)

variable {n : ℕ} {a : ℝ}

theorem QuarterPrices.of_uniform (ha : 0 ≤ a)
    (h : ∃ β p : ℕ → ℝ, Prefix n (n/4) (shortWeight n (n/4) (fun _ ↦ a)) β p ∧
      ∀ j ∈ Icc 1 (n/4),
      prefixCost n (n/4) β p j + shortCharge n (n/4) (fun _ ↦ a) j ≤
        if j = 1 then 0.67 else 0.999) :
    QuarterPrices n a := by
  obtain ⟨β, p, ht, hc⟩ := h
  refine ⟨ha, β, p, ht, fun j hj ↦ ?_⟩
  have h' := hc j hj
  refine ⟨h'.trans_lt (by split <;> norm_num), fun _ h₁ ↦ ?_⟩
  rwa [ite_eq_left h₁] at h'

theorem QuarterPrices.short (h : QuarterPrices n a)
    (hs : Spectrum n (shortWeight n (n/4) (fun _ ↦ a)) 0) :
    ShortCertified n := by
  obtain ⟨ha, β, p, ht, hc⟩ := h
  exact ⟨n/4, fun _ ↦ a, β, p, le_rfl, fun _ _ ↦ ha, ht, fun j hj ↦ (hc j hj).1, hs⟩

theorem QuarterPrices.even (h : QuarterPrices n a) (he : Even n) :
    ∃ β p, Prices n (n/4) (fun _ ↦ a) β p firstRetained := by
  obtain ⟨ha, β, p, ht, hc⟩ := h
  refine ⟨β, p, le_rfl, fun _ _ ↦ ha, ht, ?_, ?_⟩
  · intro j hj
    unfold firstRetained
    split
    · rename_i h₁
      exact (hc j hj).2 he h₁ |>.trans (by norm_num)
    · rw [sub_zero]
      exact (hc j hj).1.le
  · intro j _
    unfold firstRetained
    split <;> norm_num

theorem Grid.quarter {w : ℕ} (hn : 0 < n) (h : Grid.check n w = true) :
    QuarterPrices n (bridgeC n) := by
  let : NeZero n := ⟨hn.ne'⟩
  obtain ⟨ht, hc⟩ := Grid.sound h
  refine ⟨(Grid.coeff_eq n) ▸ Grid.coeff_nonneg n, Grid.beta w, Grid.price n, ht, ?_⟩
  intro j hj
  have h' := hc j hj
  refine ⟨h'.trans_le (by unfold Grid.limit; split <;> norm_num), fun he h₁ ↦ ?_⟩
  unfold Grid.limit at h'
  rw [ite_eq_left ⟨h₁, Nat.even_iff.mp he⟩] at h'
  exact h'.le.trans (by norm_num)

theorem odd_prices (hn : 13 ≤ n) (hu : n ≤ 256) (ho : Odd n) :
    QuarterPrices n (bridgeC n) := by
  obtain ⟨w, hw⟩ := Grid.odd_rows hn hu ho
  exact Grid.quarter (by omega) hw

theorem even_prices (hn : 128 ≤ n) (hu : n ≤ 256) (he : Even n) :
    QuarterPrices n (bridgeC n) := by
  obtain ⟨w, hw⟩ := Grid.even_rows hn hu he
  exact Grid.quarter (by omega) hw

end Erdos1045.OddCase
