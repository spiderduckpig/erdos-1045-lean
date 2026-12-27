module

public import Diameter.Defs
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
import Diameter.BuildAfterBoxPower

/-!
# Localization for the even diameter problem

Here `h` is the reciprocal order, `d` the deficit in the sign model,
and `S` and `W` the angular and free center norms.  The four comparisons
apply in successively smaller neighborhoods.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

structure Radius (S W R : ℝ) : Prop where
  s0 : 0 ≤ S
  w0 : 0 ≤ W
  r0 : 0 ≤ R
  eq : R ^ 2 = S ^ 2 + W ^ 2

variable {S W R h d B μ : ℝ}

theorem Radius.s_le (a : Radius S W R) : S ≤ R := by
  nlinarith only [a.eq, a.r0, sq_nonneg W]

theorem Radius.w_le (a : Radius S W R) : W ≤ R := by
  nlinarith only [a.eq, a.r0, sq_nonneg S]

theorem Radius.cross (a : Radius S W R) : 2 * S * W ≤ R ^ 2 := by
  linarith only [a.eq, sq_nonneg (S - W)]

theorem Radius.linear (a : Radius S W R) {u v c : ℝ} (hc : 0 ≤ c)
    (huv : u ^ 2 + v ^ 2 ≤ c ^ 2) : u * S + v * W ≤ c * R := by
  have he := mul_le_mul_of_nonneg_right huv (sq_nonneg R)
  rw [a.eq] at he
  have ht : (u * S + v * W) ^ 2 ≤ (c * R) ^ 2 := by
    rw [mul_pow, a.eq]
    linarith only [he, sq_nonneg (u * W - v * S)]
  nlinarith only [ht, mul_nonneg hc a.r0]

/-- Comparison with the zero-parameter trial after weighted real-part compression. -/
theorem first_radius (hh : 0 < h) (trial : B - 26 * h ^ 2 ≤ μ)
    (upper : μ ≤ B - 0.045 * R ^ 2 + 46 * R * h + 130 * h ^ 2) :
    R < 1100 * h := by
  by_contra! bad
  linarith only [trial, upper, sq_pos_of_pos hh, sq_nonneg (R - 1100 * h),
    mul_nonneg (sub_nonneg.mpr bad) hh.le]

/-- Comparison after pairing chords exchanged by the half-turn. -/
theorem second_radius (hh : 0 < h) (trial : B - 26 * h ^ 2 ≤ μ)
    (upper : μ ≤ B - 0.31 * R ^ 2 + 24 * R * h + 30 * h ^ 2) :
    R < 81 * h := by
  by_contra! bad
  linarith only [trial, upper, sq_pos_of_pos hh, sq_nonneg (R - 81 * h),
    mul_nonneg (sub_nonneg.mpr bad) hh.le]

/-- The preliminary comparison controls both the free parameters and sign deficit. -/
theorem third_radius (a : Radius S W R) (hh : 0 < h) (hd : 0 ≤ d)
    (upper : 0.96 * S ^ 2 + 0.46 * W ^ 2 + 0.98 * d ≤
      18 * S * h + 0.11 * W * h + 44 * h ^ 2) :
    R < 22 * h ∧ d < 135 * h ^ 2 := by
  constructor
  · by_contra! bad
    linarith only [upper, hd, a.eq, mul_le_mul_of_nonneg_right a.w_le hh.le,
      sq_pos_of_pos hh, sq_nonneg (S - 18 * h), sq_nonneg (R - 22 * h),
      mul_nonneg (sub_nonneg.mpr bad) hh.le]
  · linarith only [upper, sq_pos_of_pos hh, sq_nonneg (0.96 * S - 9 * h),
      sq_nonneg (0.46 * W - 0.055 * h)]

/-- The refined comparison separates all words at scaled distance at least ten. -/
theorem final_deficit (hh : 0 < h)
    (upper : 0.98 * S ^ 2 + 0.46 * W ^ 2 + 0.99 * d ≤
      5.56 * S * h + 0.01 * W * h + 1.39 * h ^ 2) :
    d < 10 * h ^ 2 := by
  linarith only [upper, sq_pos_of_pos hh, sq_nonneg (0.98 * S - 2.78 * h),
    sq_nonneg (0.46 * W - 0.005 * h)]

/-- The initial estimates on the two orthogonal components already imply entry. -/
theorem entry (a : Radius S W R) {t q M X Xd Xc : ℝ}
    (ht : t ≤ 1) (hm : M ≤ 8.176 * t)
    (hq : q ^ 2 ≤ 23.2 * (1 - t) + 0.01)
    (hx : X ≤ M + 0.5) (hsum : X = Xd + Xc)
    (hxd : 0.73 * S ^ 2 ≤ Xd) (hw : 0.49 * W ^ 2 ≤ 0.126 * q ^ 2 + Xc) :
    R < 4.3 := by
  by_contra! bad
  linarith only [a.eq, ht, hm, hq, hx, hsum, hxd, hw, sq_nonneg S,
    bad, sq_nonneg (R - 4.3)]

section Moves

variable {ι : Type*} [Fintype ι]

/-- Full-period Hamming distance, including the antipodal slots. -/
def changes (s t : ι → Bool) : ℕ :=
  (Finset.univ.filter (fun i => s i ≠ t i)).card

theorem changes_triangle (s t u : ι → Bool) :
    changes s u ≤ changes s t + changes t u := by
  classical
  unfold changes
  refine le_trans (Finset.card_le_card ?_) (Finset.card_union_le _ _)
  intro i hi
  have hne := (Finset.mem_filter.mp hi).2
  by_cases h : s i = t i
  · exact Finset.mem_union.mpr (.inr (Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, fun e => hne (h.trans e)⟩))
  · exact Finset.mem_union.mpr (.inl (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩))

variable (valid balanced : (ι → Bool) → Prop) (score : (ι → Bool) → ℝ)
    {N : ℝ} (hN : 0 ≤ N) (hbest : ∀ t, valid t → score t ≤ B)
    (move : ∀ s, valid s → ¬ balanced s → N * (B - score s) ≤ 135 →
      ∃ t, valid t ∧ changes s t ≤ 4 ∧ 6 ≤ N * (score t - score s))

include hN hbest move in
theorem improve_to_balanced (k : ℕ) (s : ι → Bool) (hs : valid s)
    (hsmall : N * (B - score s) ≤ 135)
    (hbudget : N * (B - score s) < 6 * ((k : ℝ) + 1)) :
    ∃ t, valid t ∧ balanced t ∧ changes s t ≤ 4 * k := by
  induction k generalizing s with
  | zero =>
    by_cases hb : balanced s
    · exact ⟨s, hs, hb, by simp [changes]⟩
    obtain ⟨t, ht, _, hgain⟩ := move s hs hb hsmall
    have hn := mul_nonneg hN (sub_nonneg.mpr (hbest t ht))
    rw [Nat.cast_zero] at hbudget
    linarith only [hn, hgain, hbudget]
  | succ k ih =>
    by_cases hb : balanced s
    · exact ⟨s, hs, hb, by simp [changes]⟩
    obtain ⟨t, ht, hstep, hgain⟩ := move s hs hb hsmall
    rw [Nat.cast_succ] at hbudget
    obtain ⟨u, hu, hbu, htu⟩ := ih t ht (by linarith only [hsmall, hgain])
      (by linarith only [hbudget, hgain])
    refine ⟨u, hu, hbu, ?_⟩
    have htri := changes_triangle s t u
    omega

include hN hbest move in
theorem near_balanced (s : ι → Bool) (hs : valid s)
    (hsmall : N * (B - score s) ≤ 135) :
    ∃ t, valid t ∧ balanced t ∧ changes s t ≤ 88 := by
  exact improve_to_balanced valid balanced score hN hbest move 22 s hs hsmall
    (by norm_num; linarith only [hsmall])

end Moves

end Erdos1045.Tail
