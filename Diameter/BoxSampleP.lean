module

public import Diameter.Defs
public import Diameter.BoxSampleColumns

@[expose] public section

namespace Erdos1045.Box.Cert

open Filters Filters.Grid GridModel Real

def pCheck (m : ℕ) (t : Columns) (a : Sample) : Bool :=
  decide (2 * ((radiusCol m a.x t.re)^2 + (radiusCol m a.x t.im)^2) * 10000000^2 ≤
    ((a.p : ℤ) * m * unit)^2)

theorem pCheck_sound {m : ℕ} [NeZero m] {t : Columns} {a : Sample}
    (ht : columnsCheck m t = true) (h : pCheck m t a = true) :
    2 * ‖Tail.first (field (word m a.x))‖ ^ 2 ≤ ((a.p : ℝ) / 10000000)^2 := by
  have he : 2 * ((radiusCol m a.x t.re : ℝ)^2 + (radiusCol m a.x t.im : ℝ)^2) *
      (10000000 : ℝ)^2 ≤ ((a.p : ℝ) * m * unit)^2 := by
    exact_mod_cast (of_decide_eq_true h)
  obtain ⟨h₁,h₂⟩ := columns_sound ht
  have hc := pow_le_pow_left₀ (abs_nonneg _) (sum_col h₁ cos_add_pi a.x) 2
  have hs := pow_le_pow_left₀ (abs_nonneg _) (sum_col h₂ sin_add_pi a.x) 2
  rw [sq_abs, mul_pow] at hc hs
  have hr : Tail.first (field (word m a.x)) = coeff (field (word m a.x)) 1 := by
    rw [Tail.first_eq_hat, coeff, Nat.cast_one]
    rfl
  have hm := NeZero.pos m
  rw [hr, ← power_eq_coeff, power, ← mul_div_assoc, div_pow,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have hu : 0 < (unit : ℝ)^2 := by unfold unit; positivity
  apply le_of_mul_le_mul_left _ hu
  rw [Nat.cast_mul, Nat.cast_ofNat]
  linarith only [hc, hs, he]

theorem pv_sound {m scale : ℕ} [NeZero m] {t : Columns} {g : Tables}
    {xs : List Sample} (hs : 0 < scale)
    (ht : columnsCheck m t = true) (hg : tablesCheck (2*m) scale g = true)
    (hc : xs.all (fun a => pCheck m t a && vCheck m scale g a) = true) :
    ∀ a ∈ xs, a.PV m := by
  intro a ha
  have he := List.all_eq_true.mp hc a ha
  rw [Bool.and_eq_true] at he
  obtain ⟨hp,hv⟩ := he
  exact ⟨pCheck_sound ht hp, vCheck_sound hs hg hv⟩

end Erdos1045.Box.Cert
