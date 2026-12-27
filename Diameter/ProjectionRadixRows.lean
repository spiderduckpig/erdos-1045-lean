module

public import Diameter.MatrixCheck
public import Diameter.MatrixFixed
import Diameter.BuildAfterSmallFastFrame

/-!
# Integer residual test for a packed quadratic form

A common positive denominator suffices for all matrix entries. The test
checks a lower triangle of integral intervals and never constructs the
individual rational coefficients.
-/

@[expose] public section

namespace Erdos1045.Sine.Integral

open SecantMatrix SecantMatrix.Fixed Finset

def bounds (s b : ℕ) (v : Ball) : Bounds :=
  let h := (b:ℤ)^2
  ⟨(-h * (v.c + v.r)) / s, -((h * (v.c - v.r)) / s)⟩

theorem bounds_holds {s : ℕ} {v : Ball} {x : ℝ} (b : ℕ) (hs : 0 < s)
    (hv : Holds v s x) : (bounds s b v).Holds (-((b:ℝ)^2) * x) := by
  have hpos : 0 < (s:ℝ) := by positivity
  have div (i : ℤ) : ((i / (s:ℤ) : ℤ) : ℝ) * s ≤ (i:ℝ) := by
    exact_mod_cast Int.ediv_mul_le i (by positivity : (s:ℤ) ≠ 0)
  have hu := div (-((b:ℤ)^2) * (v.c + v.r))
  have hl := div ((b:ℤ)^2 * (v.c - v.r))
  rw [Holds,abs_le] at hv
  have ha := mul_le_mul_of_nonneg_left hv.1 (sq_nonneg (b:ℝ))
  have hb := mul_le_mul_of_nonneg_left hv.2 (sq_nonneg (b:ℝ))
  simp only [Bounds.Holds,bounds,Int.cast_neg]
  push_cast at hu hl
  constructor
  · apply le_of_mul_le_mul_right _ hpos
    linarith only [hu,hb]
  · apply le_of_mul_le_mul_right _ hpos
    linarith only [hl,ha]

def rows (n s : ℕ) (T : ℕ → ℕ → Ball) (Z : ℕ → ℕ → ℤ) (b t : ℕ) : Bool :=
  allRows (fun i => allRows (fun j =>
    decide (((if i = j then (n : ℤ) * t + 1 else 0) - t) ≤
      margin (decide (i = j)) (bounds s b (T i j)) (dotZ n Z i j))) (i+1)) n

theorem negative {ι : Type*} [Fintype ι] [DecidableEq ι] {n s b t : ℕ}
    {T : ℕ → ℕ → Ball} {Z : ℕ → ℕ → ℤ} {A : ι → ι → ℝ}
    (r : ι → ℕ) (hr : Function.Injective r) (hn : Fintype.card ι = n)
    (hlt : ∀ i, r i < n) (hs : 0 < s) (ha : ∀ i j, A i j = A j i)
    (he : ∀ i j, Holds (T (r i) (r j)) s (A i j))
    (hc : rows n s T Z b t = true) : NegDef A := by
  let Y : ι → Fin n → ℤ := fun i k => Z (r i) k.val
  let B (i j : ι) := bounds s b (T (r i) (r j))
  let M (i j : ι) := if r j ≤ r i then B i j else B j i
  have hm (i j : ι) (hji : r j ≤ r i) :
      ((if i = j then (Fintype.card ι : ℤ) * t + 1 else 0) - t) ≤
      margin (decide (i = j)) (B i j) (gram Y i j) := by
    have h := of_decide_eq_true (allRows_sound (allRows_sound hc (r i) (hlt i)) (r j)
      (Nat.lt_succ_of_le hji))
    simpa only [dotZ,sumZ_eq,gram,B,Y,hn,hr.eq_iff] using h
  refine negDef_of_passes (b := (b:ℤ)) (Z := Y) (B := M) ha ?_ ?_
  · intro i j
    push_cast
    by_cases hji : r j ≤ r i
    · rw [show M i j = B i j from ite_eq_left hji]
      exact bounds_holds b hs (he i j)
    · rw [show M i j = B j i from ite_eq_right hji, ha i j]
      exact bounds_holds b hs (he j i)
  intro i
  have h (j : ι) :
      ((if i = j then (Fintype.card ι : ℤ) * t + 1 else 0) - t) ≤
      margin (decide (i = j)) (M i j) (gram Y i j) := by
    by_cases hji : r j ≤ r i
    · simpa only [M,ite_eq_left hji] using hm i j hji
    · have hij : i ≠ j := by intro he; subst j; exact hji le_rfl
      simpa only [M,ite_eq_right hji,hij,Ne.symm hij,gram_symm Y i j] using
        hm j i (le_of_not_ge hji)
  refine lt_of_lt_of_le ?_ (sum_le_sum (s := univ) fun j _ => h j)
  simp only [sum_sub_distrib,sum_ite_eq,mem_univ,ite_true,sum_const,card_univ,nsmul_eq_mul]
  omega

end Erdos1045.Sine.Integral
