module

public import Diameter.Defs
public import Diameter.GraphMatching
public import Diameter.SaturationEquilibrium
public import Mathlib.Order.Interval.Finset.Fin
public import Mathlib.Tactic.Linarith
import Diameter.BuildAfterFrozenCone

/-!
# The signed cut identity for contact multipliers
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Projection

open Finset

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} {μ : Fin n → Fin n → ℝ}

/-- The short arc includes both ends of the exceptional contact. -/
def cutSign (a b i : Fin n) : ℝ := if (i-a).val ≤ (b-a).val then 1 else -1

def cutSum (μ : Fin n → Fin n → ℝ) (a b : Fin n) : ℝ :=
  ∑ i, cutSign a b i * ((∑ j, μ i j) - ((n : ℝ) - 1))

theorem sum_cutSign (a b : Fin n) :
    ∑ i, cutSign a b i = 2 * ((b-a).val + 1 : ℝ) - n := by
  let f (i : Fin n) : ℝ := if i ∈ Iic (b-a) then 1 else 0
  have hsum : ∑ i, f i = ((b-a).val + 1 : ℝ) := by
    unfold f
    rw [← sum_filter, show univ.filter (fun i => i ∈ Iic (b-a)) = Iic (b-a) by
      ext i; simp]
    simp
  calc
    _ = ∑ i, (2 * f i - 1) := by
      refine Fintype.sum_equiv (Equiv.subRight a) _ _ fun i => ?_
      simp only [Equiv.subRight_apply, f, mem_Iic, Fin.le_def, cutSign]
      split <;> norm_num
    _ = _ := by rw [sum_sub_distrib, ← mul_sum, hsum]; simp

theorem sum_signed_degrees (h : Equilibrium z μ) {a b : Fin n} (hne : a ≠ b)
    (hcut : ∀ i j, (diameterGraph z).Adj i j → (i,j) ≠ (a,b) → (i,j) ≠ (b,a) →
      ((i-a).val ≤ (b-a).val ↔ (b-a).val < (j-a).val)) :
    ∑ i, cutSign a b i * ∑ j, μ i j = 2 * μ a b := by
  let f (i j : Fin n) := cutSign a b i * μ i j
  have hpair (i j : Fin n) : f i j + f j i =
      (if i = a then if j = b then 2 * μ a b else 0 else 0) +
      (if i = b then if j = a then 2 * μ a b else 0 else 0) := by
    by_cases he : (i,j) = (a,b)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he
      simp [f, cutSign, hne, h.symm j i, two_mul]
    by_cases he' : (i,j) = (b,a)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj he'
      simp [f, cutSign, hne.symm, h.symm i j, two_mul]
    have h₁ : (if i = a then if j = b then 2 * μ a b else 0 else 0) = 0 := by
      split_ifs with h₁ h₂
      · exact (he (Prod.ext h₁ h₂)).elim
      all_goals rfl
    have h₂ : (if i = b then if j = a then 2 * μ a b else 0 else 0) = 0 := by
      split_ifs with h₁ h₂
      · exact (he' (Prod.ext h₁ h₂)).elim
      all_goals rfl
    rw [h₁, h₂, add_zero]
    unfold f
    rw [h.symm j i, ← add_mul]
    by_cases hadj : (diameterGraph z).Adj i j
    · have hiff := hcut i j hadj he he'
      unfold cutSign
      split_ifs <;> first | omega | ring
    · rw [h.support i j hadj, mul_zero]
  have hs : ∑ i, ∑ j, (f i j + f j i) = 2 * μ a b + 2 * μ a b := by
    simp_rw [hpair, sum_add_distrib]
    simp [sum_ite_irrel]
  simp_rw [sum_add_distrib] at hs
  rw [sum_comm (f := fun i j => f j i)] at hs
  simp only [mul_sum]
  change ∑ i, ∑ j, f i j = _
  linarith only [hs]

/-- The cut identity uses symmetry and support. It does not need positive
multipliers on all contacts. -/
theorem cut_identity (h : Equilibrium z μ) {a b : Fin n} (hne : a ≠ b)
    (hcut : ∀ i j, (diameterGraph z).Adj i j → (i,j) ≠ (a,b) → (i,j) ≠ (b,a) →
      ((i-a).val ≤ (b-a).val ↔ (b-a).val < (j-a).val)) :
    2 * μ a b = ((n : ℝ) - 1) * (2 * ((b-a).val + 1 : ℝ) - n) + cutSum μ a b := by
  unfold cutSum
  simp only [mul_sub, sum_sub_distrib, mul_one]
  rw [sum_signed_degrees h hne hcut, ← sum_mul]
  simp only [sum_cutSign]
  ring

variable {m : ℕ} [NeZero m] {w : Fin (2*m) → ℂ} {ν : Fin (2*m) → Fin (2*m) → ℝ}

/-- Uniform form of the two cut exclusions for the finite and the large ranges. -/
theorem matched_of_cut (hm : 128 ≤ 2*m) (ht : Thrackle (diameterGraph w))
    (hfull : (diameterEdges w).card = 2*m) (h : Equilibrium w ν)
    (special : ∀ a b, (diameterGraph w).Adj a b → (b-a).val + 2 = m →
      |cutSum ν a b| ≤ 1.98 * (2 * m : ℝ))
    (general : ∀ a b, (diameterGraph w).Adj a b → (b-a).val + 3 ≤ m →
      |cutSum ν a b| ≤ 3.95 * (2 * m : ℝ)) :
    ∀ i, ∃ j, (diameterGraph w).Adj i j ∧ (j-i).val = m := by
  by_contra hmiss
  obtain ⟨a, b, he, hk, hcut⟩ := ht.exists_short_cut hfull (by omega) hmiss
  have hid := cut_identity h he.ne hcut
  push_cast at hid
  have hn : 128 ≤ (2 * m : ℝ) := by exact_mod_cast hm
  have hp : 0 ≤ (2 * m : ℝ) - 1 := by linarith
  rcases hk.eq_or_lt with hsp | hgen
  · have hs := (le_abs_self _).trans (special a b he hsp)
    have hk' : ((b-a).val : ℝ) + 2 = m := by exact_mod_cast hsp
    have hd : 2 * ((b-a).val + 1 : ℝ) - 2 * m = -2 := by linarith only [hk']
    rw [hd] at hid
    linarith only [hid, hn, hs, h.nonneg a b]
  · have hg := (le_abs_self _).trans (general a b he hgen)
    have hk' : ((b-a).val : ℝ) + 3 ≤ m := by
      exact_mod_cast (show (b-a).val + 3 ≤ m from hgen)
    have hd : 2 * ((b-a).val + 1 : ℝ) - 2 * m ≤ -4 := by linarith only [hk']
    linarith only [hid, hn, hg, h.nonneg a b, mul_le_mul_of_nonneg_left hd hp]

end Erdos1045.Projection
