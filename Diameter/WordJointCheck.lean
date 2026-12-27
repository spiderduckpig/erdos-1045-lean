module

public import Diameter.WordJoint
public import Diameter.IntervalWitness
import Diameter.BuildGroup0204

/-!
# Strict comparisons for a family of sign words against a common trial
-/

@[expose] public section

namespace Erdos1045.Word.Joint

open Filters

/-- U is in units of one trillionth and the log threshold in units
of 10⁻²⁰. The strict comparison is integral. -/
def below (m : ℕ) (U : ℕ → ℤ) (x : ℕ) : Bool :=
  decide (x < 2 ^ m) && decide (value m x U * 10 ^ 8 < (GridTrial.targetNum (2*m) : ℤ))

def check (m : ℕ) (U : ℕ → ℤ) (codes remain : List ℕ) : Bool :=
  codes.all fun x => remain.contains x || below m U x

variable {m x : ℕ} [NeZero m] {U : ℕ → ℤ} {codes remain : List ℕ}

theorem below_sound (hm : m ≤ 63) (h : below m U x = true) :
    (∑ i : Fin m, ∑ j : Fin m, (entry U i j : ℝ) / 10^12 *
      Secant.sign (word m x) i * Secant.sign (word m x) j) < (GridTrial.target (2*m) : ℝ) := by
  simp only [below, Bool.and_eq_true, decide_eq_true_eq] at h
  have he := eval_div hm x h.1 U (10^12)
  rw [Nat.cast_pow, Nat.cast_ofNat] at he
  rw [← he, GridTrial.target, Rat.cast_div, Rat.cast_natCast, Rat.cast_pow, Rat.cast_ofNat]
  have hlt : (value m x U : ℝ) * 10^8 < (GridTrial.targetNum (2*m) : ℝ) := by
    exact_mod_cast h.2
  linarith only [hlt]

theorem check_sound (hm : m ≤ 63) (h : check m U codes remain = true) (hx : x ∈ codes) :
    x ∈ remain ∨
    (∑ i : Fin m, ∑ j : Fin m, (entry U i j : ℝ) / 10^12 *
      Secant.sign (word m x) i * Secant.sign (word m x) j) < (GridTrial.target (2*m) : ℝ) := by
  have ht := List.all_eq_true.mp h _ hx
  rw [Bool.or_eq_true] at ht
  rcases ht with ht | ht
  · exact .inl (List.contains_iff_mem.mp ht)
  · exact .inr (below_sound hm ht)

end Erdos1045.Word.Joint
