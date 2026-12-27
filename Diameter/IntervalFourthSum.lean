module

public import Diameter.Defs
public import Diameter.IntervalFourthBound
public import Diameter.IntervalFourthSteps
public import Diameter.FiltersPrices

@[expose] public section

namespace Erdos1045.Filters.ChordFourth

open Spectral Finset

def cellPrice (n : ℕ) (a : Input) (i j : ℕ) : ℤ :=
  if i=j then 0 else price (a.C.get j - a.C.get i) (a.W.get j - a.W.get i) n

def totalPrice (n : ℕ) (a : Input) := Grid.total (fun i => Grid.total (cellPrice n a i) n) n

def Costs (n : ℕ) (a : Input) : Prop :=
  QI.allN (fun i => QI.allN (fun j => decide (i = j ∨ 0 < lower (a.W.get j - a.W.get i))) n) n =
    true ∧ ((n:ℤ)^2 * totalPrice n a) * 100 ≤ 162 * R

instance (n : ℕ) (a : Input) : Decidable (Costs n a) := by unfold Costs; infer_instance

theorem sum_indices (n : ℕ) [NeZero n] (f : ZMod n → ℝ) :
    ∑ i, f i = ∑ k ∈ range n, f (k : ZMod n) := by
  rw [← Equiv.sum_comp (ZMod.finEquiv n).toEquiv f, Finset.sum_range]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Tail.finEquiv_cast]
  rfl

noncomputable def piece {n : ℕ} [NeZero n] (f : ZMod n → ℂ) (i j : ZMod n) :=
  ‖(f j - f i) / (w j - w i)‖ ^ 4

theorem sum_pieces {n : ℕ} [NeZero n] (f : ZMod n → ℂ) :
    Frozen.fourth (Tail.ratios f) =
      (∑ i ∈ range n, ∑ j ∈ range n, piece f (i:ZMod n) (j:ZMod n))/2 := by
  unfold Frozen.fourth
  rw [Tail.sum_ratios f (fun z => ‖z‖ ^ 4) (by simp), Finset.sum_comm]
  congr 1
  rw [sum_indices n]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← sum_indices n (piece f (i : ZMod n))]
  exact Equiv.sum_comp (Equiv.addLeft (i : ZMod n)) (piece f (i : ZMod n))

variable {m x : ℕ} [NeZero m] {a : Input}

noncomputable def position (m x : ℕ) [NeZero m] : ZMod (2*m) → ℂ :=
  Tail.complete (2*m) (Box.field (word m x))

theorem cell_bound (h : Valid m x a) (hc : Costs (2*m) a)
    {i j : ℕ} (hi : i < 2*m) (hj : j < 2*m) :
    piece (position m x) i j * (R:ℝ) ≤ (cellPrice (2*m) a i j : ℝ) := by
  by_cases he : i = j
  · subst i
    simp [cellPrice, piece]
  rw [cellPrice, ite_eq_right he]
  have hl := of_decide_eq_true (QI.allN_iff.mp (QI.allN_iff.mp hc.1 i hi) j hj)
  have hw := (h.w_near hj).sub (h.w_near hi)
  rw [one_add_one_eq_two] at hw
  have h₁ : (i : ℝ) < ((2*m:ℕ):ℝ) := by exact_mod_cast hi
  have h₂ : (j : ℝ) < ((2*m:ℕ):ℝ) := by exact_mod_cast hj
  exact price_bound ((h.center_near hj).sub (h.center_near hi))
    (by linarith only [h₁, h₂]) hw (hl.resolve_left he)

theorem bound (h : Valid m x a) (hc : Costs (2*m) a) :
    ((2*m:ℕ):ℝ)^2 * Frozen.fourth (Tail.ratios (position m x)) ≤ 0.9^2 := by
  let n := 2*m
  have hh : (∑ i ∈ range n, ∑ j ∈ range n, piece (position m x) i j) * (R:ℝ) ≤
      (totalPrice n a : ℝ) := by
    rw [totalPrice, Grid.total_eq, sum_mul]
    refine sum_le_sum fun i hi => ?_
    rw [Grid.total_eq, sum_mul]
    exact sum_le_sum fun j hj => cell_bound h hc (mem_range.mp hi) (mem_range.mp hj)
  have htotal : (n:ℝ)^2 * (totalPrice n a:ℝ) * 100 ≤ 162 * (R:ℝ) := by
    exact_mod_cast hc.2
  have hp : (0:ℝ) < R := by norm_num [R]
  rw [sum_pieces]
  apply (mul_le_mul_iff_left₀ hp).mp
  change (n:ℝ)^2 * ((∑ i ∈ range n, ∑ j ∈ range n, piece (position m x) i j)/2) * R ≤ _
  linarith only [htotal, mul_le_mul_of_nonneg_left hh (sq_nonneg (n:ℝ))]

end Erdos1045.Filters.ChordFourth
