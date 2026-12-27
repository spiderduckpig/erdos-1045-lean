module

public import Diameter.WordLocalized16
public import Diameter.IntervalPrices
public import Diameter.FiltersBest

/-!
# Localization of every even order from sixteen to 126
-/

@[expose] public section

namespace Erdos1045.Cone.Plain

variable {m : ℕ} [NeZero m]

omit [NeZero m] in
theorem totals (hl : 16 ≤ 2 * m) (hu : 2 * m ≤ 126) :
    Totals (2 * m) (Box.score (Word.canonical m)) := by
  intro j hj b
  have hp := prices (even_two_mul m) hl hu hj b
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)] at hp
  exact hp

theorem localizes_all (hl : 8 ≤ m) (hu : m ≤ 63) : Word.Localizes m := by
  have he := even_two_mul m
  have hn : 16 ≤ 2 * m := by omega
  have hn' : 2 * m ≤ 126 := by omega
  exact localizes_of_numeric hn hn' Dual.step (fun _ => Filters.best hl hu)
    (gridChecks he hn hn') (rectangles he hn hn') (matrixChecks he hn hn') (totals hn hn')

end Erdos1045.Cone.Plain
