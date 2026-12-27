module

public import Diameter.Defs
public import Diameter.TailSharp

/-!
# Sum of the squared cosine-kernel multipliers

The odd frequencies are paired by reflection. Two exact initial terms
and a telescoping rational majorant replace the infinite Basel sum.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Finset Real

variable {m n : ℕ}

def halfPrice (n i : ℕ) : ℝ :=
  if i = 0 then 0 else (1 / (2 * (i : ℝ) + 2)) ^ 2 + 2 / n / (2 * (i : ℝ) + 2)

theorem halfPrice_nonneg (n i : ℕ) : 0 ≤ halfPrice n i := by
  unfold halfPrice
  split <;> positivity

theorem reciprocal_step {x : ℝ} (hx : 0 < x) :
    (1 / (2 * x + 2)) ^ 2 ≤ 1 / (4 * x + 2) - 1 / (4 * (x + 1) + 2) := by
  field_simp
  linarith

theorem reciprocal_log {x : ℝ} (hx : 0 < x) : 1 / (x + 1) ≤ log (x + 1) - log x := by
  have ht := log_le_sub_one_of_pos (show 0 < x / (x + 1) by positivity)
  rw [log_div hx.ne' (by positivity)] at ht
  have he : x / (x + 1) - 1 = -(1 / (x + 1)) := by field_simp; ring
  linarith only [ht, he]

theorem halfPrice_sum (n : ℕ) (hm : 3 ≤ m) :
    (∑ i ∈ range m, halfPrice n i) ≤
      0.162 - 1 / (4 * (m : ℝ) + 2) + (n : ℝ)⁻¹ * log m := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hl : (1 : ℝ) ≤ log 3 := by
      have h := le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 2 by norm_num)
      norm_num at h
      exact h
    norm_num [sum_range_succ, halfPrice, div_eq_mul_inv]
    linarith only [mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ (n : ℝ)⁻¹),
      (by positivity : 0 ≤ (n : ℝ)⁻¹)]
  | succ i hi ih =>
    have hx : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
    have hh : halfPrice n i =
        (1 / (2 * (i : ℝ) + 2)) ^ 2 + (n : ℝ)⁻¹ * (1 / (i + 1 : ℝ)) := by
      rw [halfPrice, ite_eq_right (by omega), show 2 * (i : ℝ) + 2 = 2 * (i + 1 : ℝ) by ring]
      rw [div_eq_mul_inv (2 : ℝ) (n : ℝ), div_eq_mul_inv (2 * (n : ℝ)⁻¹),
        mul_inv_rev]
      ring
    rw [sum_range_succ, hh, Nat.cast_succ]
    linarith only [ih, reciprocal_step hx,
      mul_le_mul_of_nonneg_left (reciprocal_log hx) (by positivity : 0 ≤ (n : ℝ)⁻¹)]

def sidePrice (n i : ℕ) : ℝ := if Box.active n i then halfPrice n (i / 2) else 0

theorem sidePrice_sum [NeZero m] :
    (∑ k : ZMod (2 * m), sidePrice (2 * m) k.val) ≤
      ∑ i ∈ range m, halfPrice (2 * m) i := by
  let D := univ.filter (fun k : ZMod (2 * m) => Box.active (2 * m) k.val)
  let idx := fun k : ZMod (2 * m) => k.val / 2
  have hodd (k : ZMod (2 * m)) (hk : k ∈ D) : k.val % 2 = 1 :=
    Nat.odd_iff.mp (mem_filter.mp hk).2.1
  have hi : Set.InjOn idx D := by
    intro i hi j hj he
    have h₁ := hodd i hi
    have h₂ := hodd j hj
    unfold idx at he
    exact ZMod.val_injective _ (by omega)
  have hsub : D.image idx ⊆ range m := by
    intro i hi
    obtain ⟨k, _, rfl⟩ := mem_image.mp hi
    rw [mem_range]
    unfold idx
    have h := k.val_lt
    omega
  have hs := sum_le_sum_of_subset_of_nonneg (f := halfPrice (2 * m)) hsub
    (fun i _ _ => halfPrice_nonneg _ _)
  rw [sum_image hi] at hs
  unfold D at hs
  rw [sum_filter] at hs
  exact hs

theorem price_pair {x y v : ℝ} (hx : 0 < x) (hy : 0 < y) (hv : 0 < v)
    (he : x + y = v + 2) :
    (v / (x * y)) ^ 2 ≤ ((1 / x) ^ 2 + 2 / v / x) + ((1 / y) ^ 2 + 2 / v / y) := by
  have hb : v / (x * y) ≤ 1 / x + 1 / y := by field_simp; linarith
  have hc : 2 / (x * y) ≤ 2 / v / x + 2 / v / y := by field_simp; linarith
  have hid : (1 / x + 1 / y) ^ 2 = (1 / x) ^ 2 + (1 / y) ^ 2 + 2 / (x * y) := by
    field_simp
    ring
  linarith only [pow_le_pow_left₀ (by positivity) hb 2, hid, hc]

theorem sidePrice_active {l : ℕ} (ha : Box.active n l) :
    sidePrice n l = (1 / ((l : ℝ) + 1)) ^ 2 + 2 / n / ((l : ℝ) + 1) := by
  have h₁ := Nat.odd_iff.mp ha.1
  have h₂ := ha.2.1
  have he : 2 * ((l / 2 : ℕ) : ℝ) + 2 = (l : ℝ) + 1 := by
    exact_mod_cast (show 2 * (l / 2) + 2 = l + 1 by omega)
  rw [sidePrice, ite_eq_left ha, halfPrice, ite_eq_right (by omega), he]

theorem gamma_pair [NeZero n] (he : Even n) (k : ZMod n) :
    Box.gamma n k.val ^ 2 ≤ sidePrice n k.val + sidePrice n (-k).val := by
  by_cases ha : Box.active n k.val
  · have hl := ha.2.1
    have hk := k.val_lt
    let : NeZero k := ⟨by intro h; rw [h, ZMod.val_zero] at hl; omega⟩
    have h₁ : (k.val : ℝ) < n := by exact_mod_cast hk
    have h₂ : 0 < (n : ℝ) - k.val + 1 := by linarith
    rw [ZMod.val_neg_of_ne_zero k, sidePrice_active ha,
      sidePrice_active ((active_reflect he hk.le).mpr ha), Nat.cast_sub hk.le]
    refine (pow_le_pow_left₀ (Box.gamma_nonneg _ _) (gamma_upper ha) 2).trans ?_
    exact price_pair (by positivity) h₂ (Nat.cast_pos.mpr (NeZero.pos n)) (by ring)
  rw [Box.gamma, ite_eq_right ha, sidePrice, ite_eq_right ha, zero_pow (by decide : 2 ≠ 0),
    zero_add]
  unfold sidePrice
  split
  · exact halfPrice_nonneg _ _
  exact le_rfl

theorem gamma_sum_aux [NeZero m] (hm : 3 ≤ m) :
    (∑ k : ZMod (2 * m), Box.gamma (2 * m) k.val ^ 2) ≤
      0.324 + 2 * ((2 * m : ℕ) : ℝ)⁻¹ * log m := by
  have h := sum_le_sum (s := univ) (fun k _ => gamma_pair (even_two_mul m) k)
  have heq : (∑ k : ZMod (2 * m), sidePrice (2 * m) (-k).val) =
      ∑ k : ZMod (2 * m), sidePrice (2 * m) k.val :=
    Equiv.sum_comp (Equiv.neg _) (fun k : ZMod (2 * m) => sidePrice (2 * m) k.val)
  rw [sum_add_distrib, heq] at h
  have hs := sidePrice_sum.trans (halfPrice_sum _ hm)
  linarith only [h, hs, (by positivity : (0 : ℝ) ≤ 1 / (4 * (m : ℝ) + 2))]

theorem gamma_sum_128 [NeZero m] (hn : 128 ≤ 2 * m) :
    (∑ k : ZMod (2 * m), Box.gamma (2 * m) k.val ^ 2) ≤ 0.63 ^ 2 := by
  have hm : (64 : ℝ) ≤ m := by exact_mod_cast (show 64 ≤ m by omega)
  have hm₀ : (0 : ℝ) < m := by linarith
  have ht := log_le_sub_one_of_pos (show 0 < (m : ℝ) / 2 ^ 6 by positivity)
  rw [log_div hm₀.ne' (by positivity), log_pow] at ht
  norm_num at ht
  have hl : log m ≤ 0.066 * (m : ℝ) := by linarith only [ht, hm, log_two_lt_d9]
  refine (gamma_sum_aux (by omega : 3 ≤ m)).trans ?_
  push_cast
  field_simp
  linarith

theorem gamma_sum_10000 [NeZero m] (hn : 10000 ≤ 2 * m) :
    (∑ k : ZMod (2 * m), Box.gamma (2 * m) k.val ^ 2) ≤ 0.58 ^ 2 := by
  have hm : (5000 : ℝ) ≤ m := by exact_mod_cast (show 5000 ≤ m by omega)
  have hm₀ : (0 : ℝ) < m := by linarith
  have h := log_ray (by linarith : 10000 ≤ 2 * (m : ℝ))
  rw [log_mul (by norm_num) hm₀.ne'] at h
  refine (gamma_sum_aux (by omega : 3 ≤ m)).trans ?_
  push_cast
  field_simp
  linarith only [h, log_nonneg (by norm_num : (1 : ℝ) ≤ 2), hm]

end Erdos1045.Tail
