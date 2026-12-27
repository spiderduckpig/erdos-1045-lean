module

public import Diameter.Defs
public import Diameter.FiltersInput
public import Diameter.IntervalScore

@[expose] public section

namespace Erdos1045.Box.Cert

open Filters Filters.Grid GridModel

def vCheck (m scale : ℕ) (t : Tables) (a : Sample) : Bool :=
  decide (upper m a.x t * 10000000 ≤
    (unit : ℤ)^2 * scale * (4 * (((2*m : ℕ) : ℤ)^2 * a.v)))

theorem vCheck_sound {m scale : ℕ} [NeZero m] {t : Tables} {a : Sample}
    (hs : 0 < scale) (ht : tablesCheck (2*m) scale t = true)
    (h : vCheck m scale t a = true) :
    score (word m a.x) ≤ (a.v : ℝ) / 10000000 := by
  have he : (upper m a.x t : ℝ) * 10000000 ≤
      (unit : ℝ)^2 * scale * (4 * (((2*m : ℕ) : ℝ)^2 * a.v)) := by
    exact_mod_cast (of_decide_eq_true h)
  have h₁ := upper_sound ht a.x
  have hu : 0 < (unit : ℝ)^2 * scale := by unfold unit; positivity
  have hm := NeZero.pos m
  have hn : 0 < ((2*m : ℕ) : ℝ)^2 := by positivity
  rw [le_div_iff₀ (by norm_num : (0 : ℝ) < 10000000)]
  apply le_of_mul_le_mul_left _ hn
  apply le_of_mul_le_mul_left _ hu
  linarith only [h₁, he]

end Erdos1045.Box.Cert
