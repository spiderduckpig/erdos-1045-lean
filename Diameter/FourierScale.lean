module

public import Diameter.FourierDirBounds
public import Diameter.FourierBridge
public import Diameter.ProjectionLow

/-!
# Scaling the short-prefix tests
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral.Grid

open Finset Perimeter OddCase Projection.Bridge

/-- Coefficient used in the two parts of the finite test. -/
def rate (n : ℕ) : ℝ := if n ≤ 256 then bridgeC n else 1.5

def prefixW (n : ℕ) : ℕ → ℝ := shortWeight n (n/4) (fun _ ↦ rate n)

def margin (n : ℕ) : ℝ := if n%2 = 0 then 0.14 * n else 0

theorem margin_nonneg (n : ℕ) : 0 ≤ margin n := by
  unfold margin
  split <;> positivity

variable {n l : ℕ}

theorem t_lt (hn : 4 ≤ n) : t n < n := by unfold t; omega

theorem cq_pos (hn : 4 ≤ n) : 0 < (cq n : ℝ) := by
  have hh : 0 < cq n := by unfold cq; split_ifs <;> omega
  exact_mod_cast hh

theorem scale_pos (hn : 4 ≤ n) : 0 < (scale n : ℝ) := by
  rw [scale, Nat.cast_mul, Nat.cast_mul]
  have := sc_pos
  have := cq_pos hn
  positivity

theorem rate_eq (hn : 4 ≤ n) : rate n = (cp n : ℝ) / cq n := by
  have hn' : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  unfold rate bridgeC cp cq
  split_ifs <;> try omega
  all_goals push_cast
  all_goals norm_num
  all_goals field_simp

theorem gap_eq (n : ℕ) : (gap n : ℝ) = scale n * margin n := by
  unfold gap margin scale sc
  split <;> norm_num
  ring

variable [NeZero n]

theorem first_eq (hn : 4 ≤ n) : (first n : ℝ) = sc * tailQ n 1 := by
  rw [tailQ_one hn, first, Nat.cast_mul, Nat.cast_sub (t_lt hn).le]
  unfold t sc
  norm_num
  ring

theorem scale_coeff (hn : 4 ≤ n) (hl : 0 < l) (hl' : l ≤ n/2) :
    (scale n : ℝ) * H n (prefixW n) l =
      4 * (cq n : ℝ) * (sc * tailQ n l) + cp n * (sc * dir n (n/4) l - (t n : ℝ) * sc) := by
  change (scale n : ℝ) * coeff n (rate n) l = _
  have := cq_pos hn
  rw [coeff_formula hn _ hl hl', rate_eq hn, scale, t]
  push_cast
  field_simp
  ring

theorem rhs_le (hn : 4 ≤ n) (hb : 0 < bot n 1) :
    (rhs n : ℝ) - base n ≤ (scale n : ℝ) * H n (prefixW n) 1 := by
  have hl : 1 ≤ n/2 := by omega
  have h := (dir_bounds (by decide : 0 < 1) hl hb).1
  have h₁ : pos n 1 = true := by
    simp [pos, Nat.div_eq_of_lt (t_lt hn)]
  simp only [lowP, lowN, h₁, ite_true, Nat.cast_zero, sub_zero] at h
  rw [scale_coeff hn (by decide) hl, rhs, base]
  push_cast
  rw [first_eq hn]
  linarith only [mul_le_mul_of_nonneg_left h (Nat.cast_nonneg (cp n))]

theorem scale_margin (hn : 4 ≤ n) (hb : 0 < bot n 1) (hc : cost n ≤ rhs n) :
    ((rhs n - cost n : ℕ) : ℝ) ≤ scale n * (H n (prefixW n) 1 - margin n) := by
  rw [Nat.cast_sub hc, cost, Nat.cast_add, gap_eq]
  linarith only [rhs_le hn hb]

theorem first_margin (hn : 4 ≤ n) (hb : 0 < bot n 1) (hc : cost n ≤ rhs n) :
    margin n ≤ H n (prefixW n) 1 := by
  have h := le_trans (Nat.cast_nonneg _) (scale_margin hn hb hc)
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right h (scale_pos hn))

theorem short_mass (hn : 4 ≤ n) (hb : 0 < bot n 1) (he : Even n)
    (hw : weightTest n = true) :
    ∑ j ∈ layers n, prefixW n j < 0.32 * (n : ℝ) := by
  have he' : n % 2 = 0 := by obtain ⟨m,hm⟩ := he; omega
  simp only [weightTest, he', bne_self_eq_false, Bool.false_or, decide_eq_true_eq] at hw
  have hw' : 50 * (rhs n : ℝ) + 25 * scale n > 50 * (base n : ℝ) + 9 * n * scale n := by
    exact_mod_cast hw
  have h := rhs_le hn hb
  rw [H_one, sum_sub_distrib, sum_weights (by omega : 2 ≤ n)] at h
  apply lt_of_mul_lt_mul_left _ (scale_pos hn).le
  linarith only [hw',h]

end Erdos1045.Spectral.Grid
