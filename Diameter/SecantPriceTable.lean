module

public import Diameter.Defs
public import Diameter.SecantTicks
public import Diameter.IntervalComplex
public import Mathlib.Analysis.Real.Pi.Bounds
import Diameter.BuildAfterProjectionCached

/-!
# Checking a table of secant prices

The vertex boxes and the trigonometric layer tests are checked separately
from the integer pair inequalities. Each angle requires just one sine and
cosine enclosure, regardless of the number of references.
-/

@[expose] public section

namespace Erdos1045.Secant.Price

open Real

def within (g : ℕ) (v : ℤ) (a : QI) : Prop :=
  (v : ℚ) - 1 ≤ g * a.lo ∧ g * a.hi ≤ (v : ℚ) + 1

instance (g : ℕ) (v : ℤ) (a : QI) : Decidable (within g v a) := by
  unfold within
  infer_instance

theorem within.sound {g : ℕ} {v : ℤ} {a : QI} {x : ℝ} (h : within g v a)
    (ha : a.Holds x) : |g * x - (v : ℝ)| ≤ 1 := by
  have hl : (v : ℝ) - 1 ≤ g * (a.lo : ℝ) := by exact_mod_cast h.1
  have hu : g * (a.hi : ℝ) ≤ (v : ℝ) + 1 := by exact_mod_cast h.2
  have hg : 0 ≤ (g : ℝ) := Nat.cast_nonneg _
  exact abs_le.mpr
    ⟨by linarith only [hl, mul_le_mul_of_nonneg_left ha.1 hg],
     by linarith only [hu, mul_le_mul_of_nonneg_left ha.2 hg]⟩

def withinVertex (g : ℕ) (v : Tick) (a : CQI) : Bool :=
  decide (within g v.x a.re ∧ within g v.y a.im)

theorem withinVertex_sound {g : ℕ} {v : Tick} {a : CQI} {z : ℂ}
    (h : withinVertex g v a = true) (ha : a.Holds z) : v.Near (g * z) 1 := by
  have hc : within g v.x a.re ∧ within g v.y a.im := of_decide_eq_true h
  simpa only [Tick.Near, Complex.mul_re, Complex.mul_im, Complex.natCast_re,
    Complex.natCast_im, zero_mul, sub_zero, add_zero] using
      And.intro (hc.1.sound ha.1) (hc.2.sound ha.2)

def trigCheck (p c s : ℤ) (b : ℚ) (terms : ℕ) : Bool :=
  decide (b < 1 ∧ (c : ℚ) ≤ p * ((QI.point b).cos terms).lo ∧
    p * ((QI.point b).sin terms).hi ≤ (s : ℚ))

theorem trigCheck_sound {p c s : ℤ} {b : ℚ} {terms : ℕ} (hp : 0 < p)
    (h : trigCheck p c s b terms = true) :
    (b : ℝ) < π / 2 ∧ (c : ℝ) ≤ p * cos b ∧ (p : ℝ) * sin b ≤ s := by
  have hc : b < 1 ∧ (c : ℚ) ≤ p * ((QI.point b).cos terms).lo ∧
      p * ((QI.point b).sin terms).hi ≤ (s : ℚ) := of_decide_eq_true h
  have hp' : 0 ≤ (p : ℝ) := by exact_mod_cast hp.le
  refine ⟨(show (b : ℝ) < 1 by exact_mod_cast hc.1).trans (by linarith only [Real.pi_gt_three]),
    ?_, ?_⟩
  · refine le_trans ?_ (mul_le_mul_of_nonneg_left ((QI.holds_point b).cos terms).1 hp')
    exact_mod_cast hc.2.1
  · refine le_trans (mul_le_mul_of_nonneg_left ((QI.holds_point b).sin terms).2 hp') ?_
    exact_mod_cast hc.2.2

variable {n : ℕ} {g : ℕ} {p q : ℤ} {Z W : Fin n → Tick}
  {z w : Fin n → ℂ} {b : Fin n → Fin n → ℚ}
  {c s r l k : Fin n → Fin n → ℤ}

def ticksCheck (p q : ℤ) (Z W : Fin n → Tick) (c s r l k : Fin n → Fin n → ℤ) : Bool :=
  (List.finRange n).all fun i ↦ (List.finRange n).all fun j ↦
    if j < i then decide (Pass (Z i - Z j) (W i - W j) p q (c i j) (s i j)
      (l i j) (k i j) (r i j)) else true

theorem ticksCheck_sound (ht : ticksCheck p q Z W c s r l k = true)
    (i j : Fin n) (hj : j < i) :
    Pass (Z i - Z j) (W i - W j) p q (c i j) (s i j) (l i j) (k i j) (r i j) := by
  have hi := List.all_eq_true.mp ht i (List.mem_finRange _)
  have hh := List.all_eq_true.mp hi j (List.mem_finRange _)
  simpa only [ite_eq_left hj, decide_eq_true_eq] using hh

/-- Soundness of the integer checks on all triangular pairs. -/
theorem pairTests_of_ticks (ht : ticksCheck p q Z W c s r l k = true)
    (hg : 0 < g) (hp : 0 < p) (hq : 0 < q)
    (hz : ∀ i, (Z i).Near (g * z i) 1) (hw : ∀ i, (W i).Near (g * w i) 1)
    (ha : ∀ i j, j < i → (b i j : ℝ) < π / 2 ∧
      (c i j : ℝ) ≤ p * cos (b i j) ∧ (p : ℝ) * sin (b i j) ≤ s i j) :
    PairTests w z (fun i j ↦ (b i j : ℝ)) (fun i j ↦ (r i j : ℝ) / p)
      (fun i j ↦ (l i j : ℝ) / q) (fun i j ↦ (k i j : ℝ) / q) := by
  intro i j hij
  obtain ⟨hB, hc, hs⟩ := ha i j hij
  have h := (ticksCheck_sound ht i j hij).sound ((hz i).sub (hz j)) ((hw i).sub (hw j))
    hB (by exact_mod_cast hp) (by exact_mod_cast hq) hc hs
  have hgn : (g : ℂ) ≠ 0 := by exact_mod_cast hg.ne'
  rwa [← mul_sub, ← mul_sub, mul_div_mul_left _ _ hgn] at h

theorem injective_of_ticks (ht : ticksCheck p q Z W c s r l k = true)
    (hz : ∀ i, (Z i).Near (g * z i) 1) (hw : ∀ i, (W i).Near (g * w i) 1) :
    Function.Injective z := by
  have hne (i j : Fin n) (hj : j < i) : z i ≠ z j := by
    have hP := ticksCheck_sound ht i j hj
    obtain ⟨_, _, _, _, _, hpos, _⟩ := hP
    have he := ((hz i).sub (hz j)).dot_lo ((hw i).sub (hw j))
    have hp : 0 < dot (g * z i - g * z j) (g * w i - g * w j) :=
      lt_of_lt_of_le (by exact_mod_cast hpos) he
    intro h
    simp [h, dot] at hp
  intro i j h
  exact (lt_trichotomy i j).elim (fun hij ↦ (hne j i hij h.symm).elim)
    (fun hij ↦ hij.resolve_right (fun hji ↦ hne i j hji h))

end Erdos1045.Secant.Price
