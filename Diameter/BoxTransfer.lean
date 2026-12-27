module

public import Diameter.Defs
public import Diameter.BoxTriple
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Diameter.BuildAfterFrozenProduct

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Word Finset Real
open scoped Fin.NatCast

def scaledGain {n : ℕ} (s t : Fin n → Bool) : ℝ :=
  (n : ℝ) ^ 2 * (score t - score s)

def price (m j : ℕ) : ℝ := -32 * amplitude (2 * m) ^ 2 * kernel (2 * m) j

def transferGain (m a b : ℕ) : ℝ :=
  32 * amplitude (2 * m) ^ 2 * (kernelPrefix m a - kernelPrefix m b)

def Far (m j : ℕ) : Prop := m < 4 * j ∧ 12 * j < 5 * m

theorem amplitude_lb {n : ℕ} (hn : 2 ≤ n) : 1.57 < amplitude n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : (0 : ℝ) < n := by linarith
  have hu : π / (2 * (n : ℝ)) < π / 2 := by
    rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
    nlinarith [mul_lt_mul_of_pos_left hn' pi_pos]
  calc
    (1.57 : ℝ) < π / 2 := by linarith [pi_gt_d2]
    _ = (n : ℝ) * (π / (2 * n)) := by field_simp
    _ < amplitude n := mul_lt_mul_of_pos_left (lt_tan (by positivity) hu) hp

theorem price_lower {m j : ℕ} (hm : 0 < m) (hK : kernel (2 * m) j < -0.083) :
    6.5 < price m j := by
  have h := amplitude_lb (n := 2 * m) (by omega)
  have ha : (1.57 : ℝ) ^ 2 < amplitude (2 * m) ^ 2 := by nlinarith
  unfold price
  nlinarith [mul_lt_mul_of_pos_left hK (sq_pos_of_pos (show 0 < amplitude (2 * m) by linarith))]

theorem transferGain_succ (m a : ℕ) : transferGain m a (a + 1) = price m (a + 1) := by
  unfold transferGain price kernelPrefix
  rw [sum_range_succ (fun k => kernel (2 * m) k) (a + 1)]
  ring

theorem transferGain_sum {a b : ℕ} (m : ℕ) (h : a ≤ b) :
    transferGain m a b = ∑ k ∈ range (b - a), price m (a + 1 + k) := by
  have he : kernelPrefix m b = kernelPrefix m a +
      ∑ k ∈ range (b - a), kernel (2 * m) (↑(a + 1 + k) : ℤ) := by
    unfold kernelPrefix
    rw [show b + 1 = a + 1 + (b - a) by omega, sum_range_add]
  rw [transferGain, he]
  simp only [price, ← mul_sum]
  ring

theorem transferGain_lower {m a b : ℕ} (hab : a < b)
    (hk : ∀ j, a < j → j ≤ b → 6.5 < price m j) :
    6.5 * ((b - a : ℕ) : ℝ) < transferGain m a b := by
  rw [transferGain_sum m hab.le]
  have h : 6.5 * ((b - a : ℕ) : ℝ) = ∑ _k ∈ range (b - a), (6.5 : ℝ) := by
    simp [mul_comm]
  rw [h]
  apply sum_lt_sum_of_nonempty (nonempty_range_iff.mpr (by omega))
  intro i hi
  have hi' := mem_range.mp hi
  exact hk _ (by omega) (by omega)

variable {m a b : ℕ} [NeZero m]

theorem switch_triple (h : a + (b + 1) ≤ m) :
    switch (triple m a (b + 1)) (a : Fin (2 * m)) = triple m (a + 1) b := by
  apply Anti.ext (anti_switch (anti_triple m _ _) _) (anti_triple m _ _)
  intro i hi
  have ha : (a : Fin (2 * m)).val = a := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (show a < 2 * m by omega)]
  have hh : i ≠ (a : Fin (2 * m)) + half m := by
    intro he
    have hh' := congrArg Fin.val he
    rw [val_add_half, ha] at hh'
    split at hh' <;> omega
  have hi' : i = (a : Fin (2 * m)) ↔ i.val = a := by rw [Fin.ext_iff, ha]
  simp only [switch, hi', hh, or_false, triple, extend, ite_eq_left hi, run]
  apply sign_eq_iff.mpr
  split <;> simp <;> omega

/-- Moving the common boundary one step depends only on its two adjacent runs. -/
theorem triple_gain (h : a + (b + 1) ≤ m) :
    scaledGain (triple m a (b + 1)) (triple m (a + 1) b) = transferGain m a b := by
  have h₁ := switch_gain (anti_triple m a (b + 1)) (a : Fin (2 * m))
  have ha : (a : Fin (2 * m)).val = a := by
    rw [Fin.val_natCast, Nat.mod_eq_of_lt (show a < 2 * m by omega)]
  have h₂ : field (triple m a (b + 1)) (a : Fin (2 * m)) = -amplitude (2 * m) := by
    simp [field, triple, extend, ha, show a < m by omega, run]
  rw [switch_triple h, h₂] at h₁
  rw [scaledGain, h₁, transferGain]
  have h₃ := triple_T h
  linear_combination 4 * amplitude (2 * m) * h₃

theorem switch_involutive (s : Fin (2 * m) → Bool) (i : Fin (2 * m)) :
    switch (switch s i) i = s := by
  funext j
  unfold switch
  split <;> simp

theorem transfer_right {s : Fin (2 * m) → Bool} (hs : Runs s a (b + 1))
    (h : a + (b + 1) ≤ m) :
    ∃ i, Runs (switch s i) (a + 1) b ∧
      scaledGain s (switch s i) = transferGain m a b := by
  obtain ⟨t, ht⟩ := hs
  have hh : Runs (switch s ((a : Fin (2 * m)) + t)) (a + 1) b := by
    refine ⟨t, ?_⟩
    have he := switch_shift s (a : Fin (2 * m)) t
    rw [show (fun i => s (i + t)) = triple m a (b + 1) from funext ht, switch_triple h] at he
    exact congrFun he.symm
  refine ⟨_, hh, ?_⟩
  rw [scaledGain, score_of_runs hh,
    score_of_runs (show Runs s a (b + 1) from ⟨t, ht⟩)]
  exact triple_gain h

theorem transfer_left {s : Fin (2 * m) → Bool} (hs : Runs s (b + 1) a)
    (h : a + (b + 1) ≤ m) :
    ∃ i, Runs (switch s i) b (a + 1) ∧
      scaledGain s (switch s i) = transferGain m a b := by
  obtain ⟨t, ht⟩ := hs
  have hh : Runs (switch s ((b : Fin (2 * m)) + t)) b (a + 1) := by
    refine ⟨t, ?_⟩
    have he := switch_shift s (b : Fin (2 * m)) t
    rw [show (fun i => s (i + t)) = triple m (b + 1) a from funext ht,
      ← switch_triple (a := b) (b := a) (m := m) (by omega), switch_involutive] at he
    exact congrFun he.symm
  refine ⟨_, hh, ?_⟩
  rw [scaledGain, score_of_runs hh,
    score_of_runs (show Runs s (b + 1) a from ⟨t, ht⟩), transferGain]
  have h₀ := triple_gain (a := b) (b := a) (m := m) (by omega)
  unfold scaledGain transferGain at h₀
  linarith

end Erdos1045.Box
