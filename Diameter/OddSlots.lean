module

public import Diameter.Defs
public import Diameter.OddSlotsPotential

/-!
# Summing the long part of a price row

For a fixed row j, the half-integer endpoints of consecutive slots
coincide. The estimate uses just one difference of the potential.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.OddCase

open Finset Perimeter.Uniform

variable {n j k : ℕ}

private theorem slot_quarter (hn : 256 ≤ n) (hj : j ≤ n/4) :
    (j : ℝ) / n ≤ 1/4 := by
  have h : 0 < (n : ℝ) := by positivity
  rw [div_le_div_iff₀ h (by norm_num), one_mul]
  exact_mod_cast (show j * 4 ≤ n by omega)

private theorem slot_step (hn : 256 ≤ n) (hj : j ≤ n/4) (hk : max 12 j < k) :
    mass j k * majorant ((j:ℝ)/n) ((k:ℝ)/n) ≤
      1.013 * (potential ((j:ℝ)/n) ((j:ℝ)/(k+1/2)) -
        potential ((j:ℝ)/n) ((j:ℝ)/(k-1/2))) := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hkn : 13 ≤ k := by omega
  have hk' : (13 : ℝ) ≤ k := by exact_mod_cast hkn
  have hjk : (j : ℝ) + 1 ≤ k := by exact_mod_cast (show j+1 ≤ k by omega)
  have hk₁ : 0 < (k : ℝ) - 1/2 := by linarith
  have hx : 0 ≤ (j : ℝ) / n := by positivity
  have hy : (j : ℝ)/n ≤ (k : ℝ)/n :=
    div_le_div_of_nonneg_right (by linarith) hnp.le
  have h₁ := slot_majorant_nonneg hx (slot_quarter hn hj) hy
  have ha : 0 ≤ (j : ℝ)/(k+1/2) := by positivity
  have hab : (j : ℝ)/(k+1/2) ≤ (j : ℝ)/(k-1/2) :=
    div_le_div_of_nonneg_left (by positivity) hk₁ (by linarith)
  have hb : (j : ℝ)/(k-1/2) ≤ 1 := (div_le_one hk₁).mpr (by linarith)
  have hxy : ((k : ℝ)/n - 0.002) * ((j : ℝ)/(k-1/2)) ≤ (j : ℝ)/n := by
    have he : ((k : ℝ)/n - 0.002)*n ≤ k-1/2 := by
      rw [sub_mul, div_mul_cancel₀ _ hnp.ne']
      linarith
    rw [← mul_div_assoc, div_le_div_iff₀ hk₁ hnp]
    linarith only [mul_le_mul_of_nonneg_right he (Nat.cast_nonneg (α := ℝ) j)]
  refine (mul_le_mul_of_nonneg_right (slot_mass_le hkn) h₁).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (slot_majorant ha hab hb hx hxy) (by norm_num)

private theorem slot_sum (hn : 256 ≤ n) (hj : j ≤ n/4) :
    (∑ k ∈ Ioc (max 12 j) (n/4), mass j k * majorant ((j:ℝ)/n) ((k:ℝ)/n)) ≤
      1.013 * (potential ((j:ℝ)/n) ((j:ℝ)/(((n/4:ℕ):ℝ)+1/2)) -
        potential ((j:ℝ)/n) ((j:ℝ)/(((max 12 j:ℕ):ℝ)+1/2))) := by
  let K (k : ℕ) := potential ((j:ℝ)/n) ((j:ℝ)/(k-1/2))
  have hK (k : ℕ) : K (k+1) = potential ((j:ℝ)/n) ((j:ℝ)/(k+1/2)) := by
    unfold K
    rw [Nat.cast_add, Nat.cast_one, show (k:ℝ)+1-1/2 = k+1/2 by ring]
  have hi : Ioc (max 12 j) (n/4) = Ico (max 12 j + 1) (n/4+1) := by
    ext k
    simp only [mem_Ioc, mem_Ico]
    omega
  rw [hi, ← hK, ← hK, ← sum_Ico_sub K (by omega : max 12 j + 1 ≤ n/4 + 1), Finset.mul_sum]
  refine sum_le_sum fun k hk ↦ ?_
  rw [hK]
  exact slot_step hn hj (mem_Ico.mp hk).1

private theorem slot_upper_endpoint (hn : 256 ≤ n) (hj : j ≤ n/4) :
    potential ((j:ℝ)/n) ((j:ℝ)/(((n/4:ℕ):ℝ)+1/2)) ≤ terminal ((j:ℝ)/n) := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  have hr : ((n/4:ℕ):ℝ) * 4 ≤ n := by exact_mod_cast (show (n/4)*4 ≤ n by omega)
  have hj' : (j:ℝ) ≤ ((n/4:ℕ):ℝ) := by exact_mod_cast hj
  have hx : 0 ≤ (j:ℝ)/n := by positivity
  rw [← slot_last hx]
  refine slot_potential (by positivity) ?_ ((div_le_one (by positivity)).mpr (by linarith))
    hx (slot_quarter hn hj)
  rw [← mul_div_assoc, div_le_div_iff₀ hnp (by positivity)]
  have he : 3.968 * (((n/4:ℕ):ℝ)+1/2) ≤ n := by linarith
  linarith only [mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α := ℝ) j)]

private theorem slot_lower_endpoint (hn : 256 ≤ n) (hj : j ≤ n/4) :
    start j ((j:ℝ)/n) ≤ potential ((j:ℝ)/n) ((j:ℝ)/(((max 12 j:ℕ):ℝ)+1/2)) := by
  have hn' : (256 : ℝ) ≤ n := by exact_mod_cast hn
  have hnp : (0 : ℝ) < n := by linarith
  rw [start]
  split
  · rename_i hj'
    have hv : 5 * ((j:ℝ)/n) ≤ 2*(j:ℝ)/25 := by
      rw [← mul_div_assoc, div_le_div_iff₀ hnp (by norm_num)]
      linarith only [mul_le_mul_of_nonneg_left hn' (Nat.cast_nonneg (α := ℝ) j),
        Nat.cast_nonneg (α := ℝ) j]
    rw [max_eq_left (by omega : j ≤ 12), Nat.cast_ofNat,
      show (j:ℝ)/(12+1/2) = 2*(j:ℝ)/25 by ring, potential, min_eq_right hv,
      sub_self, mul_zero, add_zero]
  · have hle : (j:ℝ) ≤ ((max 12 j:ℕ):ℝ) := by exact_mod_cast (le_max_right 12 j)
    exact slot_nonneg (by positivity) ((div_le_one (by positivity)).mpr (by linarith))
      (by positivity) (slot_quarter hn hj)

theorem tail_slots (hn : 256 ≤ n) (_hj : 0 < j) (hj' : j ≤ n/4) :
    (∑ k ∈ Ioc (max 12 j) (n/4), mass j k * majorant ((j:ℝ)/n) ((k:ℝ)/n)) ≤
      1.013 * (terminal ((j:ℝ)/n) - start j ((j:ℝ)/n)) :=
  (slot_sum hn hj').trans (mul_le_mul_of_nonneg_left
    (sub_le_sub (slot_upper_endpoint hn hj') (slot_lower_endpoint hn hj')) (by norm_num))

end Erdos1045.OddCase
