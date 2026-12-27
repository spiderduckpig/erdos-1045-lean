module

public import Diameter.ProjectionConeJ
public import Diameter.ProjectionSums

/-!
# Trace and squared trace bounds for the cone multiplier
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset Real

variable {n h : ℕ}

private def three (a b c : ℝ) (f : ℕ → ℝ) (h : ℕ) : ℝ :=
  if h = 1 then a else if h = 2 then b else if h = 3 then c else f (h+1)

private theorem three_sum (hn : 4 ≤ n) (a b c : ℝ) (f : ℕ → ℝ) :
    ∑ j ∈ Ico 1 n, three a b c f j = a + b + c + ∑ i ∈ Ioc 4 n, f i := by
  have ht : ∑ i ∈ Ico 4 n, three a b c f i = ∑ i ∈ Ioc 4 n, f i := by
    rw [← Ico_add_one_add_one_eq_Ioc, ← sum_Ico_add' _ _ _ 1]
    refine sum_congr rfl fun i hi => ?_
    have hi' := (mem_Ico.mp hi).1
    rw [three, ite_eq_right (by omega), ite_eq_right (by omega), ite_eq_right (by omega)]
  rw [sum_eq_sum_Ico_succ_bot (by omega : 1 < n),
    sum_eq_sum_Ico_succ_bot (by omega : 2 < n),
    sum_eq_sum_Ico_succ_bot (by omega : 3 < n), ht]
  norm_num [three]
  ring

private def p := three 0.345 0.35 0.37 (fun i => 1.34 * (1/(i:ℝ)))
private def q (n : ℕ) := three (0.345^2) (0.35^2) (0.37^2)
    (fun i => 1.34^2 * ((1/(i:ℝ))^2 + (2/(n:ℝ)) * (1/(i:ℝ))))

private theorem tail_pair {x y : ℝ} (hx : 0 < x) (hy : 0 < y)
    {r : ℝ} (hr : 0 < r) (he : x+y = r+2) :
    1.34*r/(x*y) ≤ 1.34 * (1/x) + 1.34 * (1/y) ∧
    (1.34*r/(x*y))^2 ≤
      1.34^2 * ((1/x)^2 + 2/r*(1/x)) + 1.34^2 * ((1/y)^2 + 2/r*(1/y)) := by
  have h₁ : 1.34*r/(x*y) ≤ 1.34 * (1/x) + 1.34 * (1/y) := by
    field_simp
    linarith
  refine ⟨h₁,(pow_le_pow_left₀ (by positivity) h₁ 2).trans ?_⟩
  have h₂ : 1/x * (1/y) ≤ 1/r * (1/x + 1/y) := by
    field_simp
    linarith
  rw [show (2:ℝ)/r = 2*(1/r) by ring]
  linarith only [h₂]

private theorem three_pair (hn : 128 ≤ n) (hl : 1 ≤ h) (hu : h ≤ n/2) :
    coneJ n h ≤ p h + p (n-h) ∧ (coneJ n h)^2 ≤ q n h + q n (n-h) := by
  by_cases h₄ : 4 ≤ h
  · rw [coneJ_tail h₄ (by omega)]
    unfold p q three
    simp only [ite_eq_right (show h ≠ 1 by omega), ite_eq_right (show h ≠ 2 by omega),
      ite_eq_right (show h ≠ 3 by omega), ite_eq_right (show n-h ≠ 1 by omega),
      ite_eq_right (show n-h ≠ 2 by omega), ite_eq_right (show n-h ≠ 3 by omega),
      Nat.cast_add, Nat.cast_one, Nat.cast_sub (by omega : h ≤ n)]
    have h₀ : (h:ℝ) < n := by exact_mod_cast (show h < n by omega)
    exact tail_pair (by positivity) (by linarith) (by linarith) (by ring)
  have h₁ : coneJ n h = p h ∧ (coneJ n h)^2 = q n h := by
    rw [coneJ, min_eq_left (by omega : h ≤ n-h)]
    rcases (show h = 1 ∨ h = 2 ∨ h = 3 by omega) with rfl | rfl | rfl <;> norm_num [p,q,three]
  have hp : 0 ≤ p (n-h) := by unfold p three; split_ifs <;> positivity
  have hq : 0 ≤ q n (n-h) := by unfold q three; split_ifs <;> positivity
  constructor <;> linarith [h₁.1,h₁.2]

private theorem pair_bound (hn : 128 ≤ n) (hh : h ∈ Ico 1 n) :
    coneJ n h ≤ p h + p (n-h) ∧ (coneJ n h)^2 ≤ q n h + q n (n-h) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp hh
  by_cases hc : h ≤ n/2
  · exact three_pair hn hl hc
  have hh' := three_pair (h := n-h) hn (by omega) (by omega)
  rw [coneJ_reflect hu.le, Nat.sub_sub_self hu.le, add_comm (p (n-h)),
    add_comm (q n (n-h))] at hh'
  exact hh'

theorem coneJ_sum [NeZero n] (hn : 128 ≤ n) :
    (∑ l : ZMod n, coneJ n l.val) / n ≤ 11.4/128 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  rw [div_le_iff₀ (by linarith : (0:ℝ) < n)]
  refine (sum_pairs_le (coneJ n) p (by simp [coneJ])
    (fun _ hi => (pair_bound hn hi).1)).trans ?_
  rw [p, three_sum (by omega), ← mul_sum]
  linarith only [hn',inv_tail_cone hn]

theorem coneJ_sq_sum [NeZero n] (hn : 128 ≤ n) :
    (∑ l : ZMod n, coneJ n l.val ^ 2) ≤ 1.76 := by
  have hn' : (128:ℝ) ≤ n := by exact_mod_cast hn
  refine (sum_pairs_le (fun i => coneJ n i ^ 2) (q n) (by simp [coneJ])
    (fun _ hi => (pair_bound hn hi).2)).trans ?_
  rw [q, three_sum (by omega), ← mul_sum, sum_add_distrib, ← mul_sum]
  have ht : 2/(n:ℝ)*(∑ i ∈ Ioc 4 n, 1/(i:ℝ)) ≤ 2*3.43/128 := by
    rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith : (0:ℝ) < n)]
    linarith only [inv_tail_cone hn]
  have hs := inv_sq_sum (by decide : 0 < 4) (by omega : 4 ≤ n)
  push_cast at hs
  linarith only [ht,hs]

end Erdos1045.Projection
