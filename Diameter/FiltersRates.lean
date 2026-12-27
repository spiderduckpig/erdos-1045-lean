module

public import Diameter.FiltersGrid
public import Diameter.TailCenter
import Diameter.BuildAfterWordSecant

@[expose] public section

namespace Erdos1045.Filters

open Finset Real

/-- First and second multiplier bounds and the elementary angle data. -/
structure Rates (n : ℕ) [NeZero n] (G H : ℝ) : Prop where
  coeff : ∀ i < n, Box.gamma n i ≤ G
  floor : ∀ i, Box.active n i → 2 ≤ 0.92*n*Box.gamma n i
  squares : (∑ i : ZMod n, Box.gamma n i.val ^ 2) ≤ H^2
  high : Box.amplitude n ≤ 1.572
  low : 0 < Box.amplitude n
  cos : 0.995 ≤ Real.cos (π/n)
  left : 6.27 ≤ 2 * (n:ℝ) * Real.sin (π/n)
  right : 2 * (n:ℝ) * Real.sin (π/n) ≤ 6.284

namespace Rates

open Grid

def bracket (n i : ℕ) : QI :=
  if Box.active n i then (qGamma n i).round (10^8) else QI.point 0

def checkOne (n i : ℕ) (G : ℚ) : Bool :=
  decide ((bracket n i).hi ≤ G) &&
    (if Box.active n i then decide ((den n i).Away ∧ 2 ≤ 0.92*n*(bracket n i).lo) else true)

def totalSq (n : ℕ) : ℕ → ℚ
  | 0 => 0
  | i+1 => totalSq n i + (bracket n i).hi ^ 2

def check (n : ℕ) (G H : ℚ) : Bool :=
  (List.range n).all (fun i => checkOne n i G) &&
  decide (totalSq n n ≤ H^2 ∧ ((halfAngle n).cos 20).Away ∧
    (amp n).hi ≤ 1.572 ∧ 0 < (amp n).lo ∧
    0.995 ≤ ((piI.scale (1/n)).cos 20).lo ∧
    6.27 ≤ 2*(n:ℚ)*(qSin n 1).lo ∧ 2*(n:ℚ)*(qSin n 1).hi ≤ 6.284)

theorem totalSq_eq (n k : ℕ) :
    (totalSq n k : ℝ) = ∑ i ∈ range k, ((bracket n i).hi : ℝ)^2 := by
  induction k with
  | zero => simp [totalSq]
  | succ k ih => rw [totalSq, Rat.cast_add, Rat.cast_pow, ih, sum_range_succ]

theorem one_sound {n i : ℕ} {G : ℚ} (h : checkOne n i G = true) :
    Box.gamma n i ≤ ((bracket n i).hi : ℝ) ∧ Box.gamma n i ≤ G ∧
    (Box.active n i → 2 ≤ 0.92*n*Box.gamma n i) := by
  rw [checkOne, Bool.and_eq_true] at h
  have hu : ((bracket n i).hi : ℝ) ≤ G := by exact_mod_cast of_decide_eq_true h.1
  have h₂ := h.2
  by_cases hi : Box.active n i
  · rw [ite_eq_left hi] at h₂
    obtain ⟨hd,hb⟩ := of_decide_eq_true h₂
    have hx : (bracket n i).Holds (Box.gamma n i) := by
      rw [bracket, ite_eq_left hi]
      exact (qGamma_holds hi hd).round _ (by decide)
    have hb' := (Rat.cast_le (K := ℝ)).mpr hb
    push_cast at hb'
    exact ⟨hx.2, hx.2.trans hu, fun _ =>
      le_trans hb'
        (mul_le_mul_of_nonneg_left hx.1 (by positivity))⟩
  · have hz : Box.gamma n i = ((bracket n i).hi : ℝ) := by
      simp [Box.gamma, bracket, hi, QI.point]
    exact ⟨hz.le, hz.le.trans hu, fun h => (hi h).elim⟩

theorem sound {n : ℕ} [NeZero n] {G H : ℚ} (h : check n G H = true) :
    Rates n G H := by
  rw [check, Bool.and_eq_true] at h
  have he (i : ℕ) (hi : i < n) := one_sound (List.all_eq_true.mp h.1 i (List.mem_range.mpr hi))
  obtain ⟨hs,ha,hu,hl,hc,he₁,he₂⟩ := of_decide_eq_true h.2
  have ham := amp_holds n ha
  have hcos := (piI_holds.scale (1/(n:ℚ))).cos 20
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_natCast, one_div (n:ℝ), inv_mul_eq_div] at hcos
  have hsin := qSin_holds n 1
  rw [Box.angle, Nat.cast_one, one_mul] at hsin
  have hu' := (Rat.cast_le (K := ℝ)).mpr hu
  have hc' := (Rat.cast_le (K := ℝ)).mpr hc
  have he₁' := (Rat.cast_le (K := ℝ)).mpr he₁
  have he₂' := (Rat.cast_le (K := ℝ)).mpr he₂
  push_cast at hu' hc' he₁' he₂'
  refine ⟨fun i hi => (he i hi).2.1, fun i hi => (he i (by have := hi.2.2; omega)).2.2 hi,
    ?_, ham.2.trans hu', ham.pos hl,
    le_trans hc' hcos.1, ?_, ?_⟩
  · have hu' : (totalSq n n : ℝ) ≤ (H:ℝ)^2 := by exact_mod_cast hs
    rw [totalSq_eq, Finset.sum_range] at hu'
    refine le_trans ?_ hu'
    rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv (fun i : ZMod n => Box.gamma n i.val ^ 2)]
    refine sum_le_sum fun i _ => ?_
    change Box.gamma n (ZMod.finEquiv n i).val ^ 2 ≤ _
    rw [Box.toZ_val]
    exact pow_le_pow_left₀ (Box.gamma_nonneg _ _) (he _ i.isLt).1 2
  · exact le_trans he₁'
      (mul_le_mul_of_nonneg_left hsin.1 (by positivity))
  · exact (mul_le_mul_of_nonneg_left hsin.2 (show 0 ≤ 2*(n:ℝ) by positivity)).trans
      he₂'

end Rates
end Erdos1045.Filters
