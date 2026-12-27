module

public import Diameter.Defs
public import Diameter.OddSimple
public import Diameter.IntervalPi

/-!
# Small odd orders by rational price checks

Each logarithmic lower bound is checked by an exponential upper bound.
Only the sine, cosine and exponential Taylor enclosures and a short rational
interval for π are needed.
-/

@[expose] public section

namespace Erdos1045.OddCase

open Perimeter Real
open QI (holds_pi holds_point point)

def piBox : QI := ⟨31415926/10000000, 31415927/10000000⟩

theorem piBox_holds : piBox.Holds Real.pi :=
  holds_pi.weaken (by decide +kernel)

def angleBox (n k : ℕ) := piBox.scale (k / (n : ℚ))

def sBox (n k : ℕ) := (angleBox n k).sin 12

def cBox (n k : ℕ) := (angleBox n k).cos 12

theorem angleBox_holds (n k : ℕ) : (angleBox n k).Holds (angle n k) := by
  have h := piBox_holds.scale (k / (n : ℚ))
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast, div_mul_eq_mul_div, mul_comm] at h
  exact h

theorem sBox_holds (n k : ℕ) : (sBox n k).Holds (sin (angle n k)) :=
  (angleBox_holds n k).sin 12

theorem cBox_holds (n k : ℕ) : (cBox n k).Holds (cos (angle n k)) :=
  (angleBox_holds n k).cos 12

theorem simple_of_checks (n k : ℕ) (K t : ℚ) (hK : 0 < K)
    (h₁ : (sBox n k).sq.hi ≤ ((cBox n k).scale K).lo)
    (h₂ : (sBox n k * (piBox.scale (1 / 2) - angleBox n k)).hi ≤ (K * t))
    (ht : (point t).ExpOK 14)
    (h₃ : (((point t).exp 14).scale K).hi ≤ (point K + cBox n k).lo) :
    Simple (angle n k) K := by
  have hp : (piBox.scale (1/2)).Holds (Real.pi / 2) := by
    have h := piBox_holds.scale (1/2)
    rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
      show (1 : ℝ) / 2 * Real.pi = Real.pi / 2 by ring] at h
    exact h
  have hu := ((sBox_holds n k).mul (hp.sub (angleBox_holds n k))).le_of_hi_le_lo
    (holds_point (K * t)) h₂
  rw [Rat.cast_mul] at hu
  have he := (((holds_point t).exp 14 ht).scale K).le_of_hi_le_lo
    ((holds_point K).add (cBox_holds n k)) h₃
  have hk : 0 < (K : ℝ) := Rat.cast_pos.mpr hK
  have hlog : Real.exp t ≤ 1 + cos (angle n k) / K := by
    apply le_of_mul_le_mul_left _ hk
    rw [mul_add, mul_one, mul_div_cancel₀ _ hk.ne']
    exact he
  have hlog' := (Real.le_log_iff_exp_le ((Real.exp_pos _).trans_le hlog)).mpr hlog
  exact ⟨(sBox_holds n k).sq.le_of_hi_le_lo ((cBox_holds n k).scale K) h₁,
    hu.trans (mul_le_mul_of_nonneg_left hlog' hk.le)⟩

theorem ratio_of_check (n k : ℕ) (K A : ℚ)
    (h : K ≤ ((cBox n k).scale A).lo) : (K : ℝ) ≤ A * cos (angle n k) :=
  (holds_point K).le_of_hi_le_lo ((cBox_holds n k).scale A) h

theorem thirdCosts_of_checks (n : ℕ) (K L A C D : ℚ)
    (h₁ : (sBox n 1 * point L + sBox n 2 * cBox n 1 * point A).hi ≤
      (sBox n 3 * point C).lo)
    (h₂ : (sBox n 2 * point K).hi ≤ (sBox n 3 * point D).lo) :
    ThirdCosts n K L A C D := by
  constructor
  · exact (((sBox_holds n 1).mul (holds_point L)).add
      (((sBox_holds n 2).mul (cBox_holds n 1)).mul (holds_point A))).le_of_hi_le_lo
      ((sBox_holds n 3).mul (holds_point C)) h₁
  · exact ((sBox_holds n 2).mul (holds_point K)).le_of_hi_le_lo
      ((sBox_holds n 3).mul (holds_point D)) h₂

end Erdos1045.OddCase
