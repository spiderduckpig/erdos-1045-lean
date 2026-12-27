module

public import Diameter.Defs
public import Diameter.IntervalPrice16
public import Diameter.IntervalComparison
import Diameter.BuildAfterWordFiltered

@[expose] public section

namespace Erdos1045.Cone.Plain

variable {n j : ℕ}

theorem score_cap (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126) :
    Box.score (Word.canonical (n/2)) ≤ (scoreCap n : ℝ) := by
  by_cases h₁ : n = 16
  · subst n
    exact score16
  by_cases h₂ : n = 22
  · subst n
    exact score22
  rw [scoreCap, ite_eq_right h₁, ite_eq_right h₂]
  obtain ⟨m, hm⟩ := he
  rw [← two_mul] at hm
  subst n
  have hk : 0 < ((2*m : ℕ) : ℝ)^2 := by positivity
  have hg := GridModel.target_gap (m := m) (by omega) (by omega)
  rw [mul_comm] at hg
  have h := (lt_div_iff₀ hk).mpr hg
  rw [Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  rw [Rat.cast_add, Rat.cast_div, Rat.cast_div, Rat.cast_pow, Rat.cast_natCast,
    Rat.cast_ofNat, Rat.cast_ofNat]
  rw [show (299369 : ℝ)/1000000 = 0.299369 by norm_num]
  linarith only [h]

theorem prices (he : Even n) (hl : 16 ≤ n) (hu : n ≤ 126)
    (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    0 ≤ w.d n ((prev n j false : ℝ)/10000) (constants1 n) b ∧
    0 ≤ w.zeta n ∧
      w.total n ((mu0 n : ℝ)/1000000) (Box.score (Word.canonical (n/2))) ≤
        (target n j b : ℝ)/10000 :=
  prices_of_le he hl hu hj b (score_cap he hl hu)

end Erdos1045.Cone.Plain
