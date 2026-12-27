module

public import Diameter.FiltersStability
public import Diameter.BoxPower

@[expose] public section

noncomputable section

namespace Erdos1045.Filters.Local

open Box Word Real Finset
open scoped Fin.NatCast

variable {m : ℕ} [NeZero m]

/-- Half the unnormalized third Fourier pairing with the cosine or sine. -/
def component {n : ℕ} (s : Fin n → Bool) (q : ℝ → ℝ) : ℝ :=
  (∑ i, q (wave n 3 i.val) * sigma s i) / 2

def Oriented (s : Fin (2*m) → Bool) : Prop :=
  ∀ t : Fin (2*m), component (fun i => s (i + t)) cos ≤ component s cos

theorem orient (s : Fin (2*m) → Bool) : ∃ t : Fin (2*m), Oriented (fun i => s (i + t)) := by
  obtain ⟨t, _, ht⟩ := Finset.univ.exists_max_image
    (fun t : Fin (2*m) => component (fun i => s (i+t)) cos) Finset.univ_nonempty
  refine ⟨t, fun u => ?_⟩
  simpa only [add_assoc] using ht (u + t) (mem_univ _)

theorem Oriented.nonneg {s : Fin (2*m) → Bool} (h : Oriented s) (hs : Anti s) :
    0 ≤ component s cos := by
  have hh := h (half m)
  have he : component (fun i => s (i + half m)) cos = -component s cos := by
    unfold component
    have hneg (i : Fin (2*m)) :
        sigma (fun j => s (j + half m)) i = -sigma s i := sigma_anti hs i
    simp only [hneg, mul_neg, sum_neg_distrib, neg_div]
  linarith

theorem wave_end {n : ℕ} (hn : 0 < n) (l : ℕ) :
    wave n l n = (l : ℝ) * (2 * Real.pi) := by
  unfold wave angle
  push_cast
  field_simp

theorem shift_wave (i t : Fin (2*m)) :
    cos (wave (2*m) 3 ((i + t).val : ℤ) - wave (2*m) 3 t.val) =
      cos (wave (2*m) 3 i.val) := by
  have hm := NeZero.pos m
  rw [Fin.val_add_eq_ite]
  split
  · rw [Nat.cast_sub (by omega), Nat.cast_add, wave_sub, wave_add,
      wave_end (by omega : 0 < 2*m), add_sub_right_comm, add_sub_cancel_right,
      Real.cos_sub_nat_mul_two_pi]
  · rw [Nat.cast_add, wave_add, add_sub_cancel_right]

theorem component_shift (s : Fin (2*m) → Bool) (t : Fin (2*m)) :
    component (fun i => s (i+t)) cos =
    component s cos * cos (wave (2*m) 3 t.val) +
      component s sin * sin (wave (2*m) 3 t.val) := by
  let a := wave (2*m) 3 t.val
  have h : ∑ i, cos (wave (2*m) 3 i.val) * sigma (fun j => s (j+t)) i =
      ∑ i : Fin (2*m), cos (wave (2*m) 3 i.val - a) * sigma s i := by
    refine Fintype.sum_equiv (Equiv.addRight t) _ _ fun i => ?_
    change _ = cos (wave (2*m) 3 (i+t).val - wave (2*m) 3 t.val) * sigma s (i+t)
    rw [shift_wave]
    rfl
  unfold component
  rw [h]
  have h' (i : Fin (2*m)) : cos (wave (2*m) 3 i.val - a) * sigma s i =
      cos (wave (2*m) 3 i.val) * sigma s i * cos a +
      sin (wave (2*m) 3 i.val) * sigma s i * sin a := by rw [Real.cos_sub]; ring
  simp only [h', sum_add_distrib, ← sum_mul]
  unfold a
  ring

def stepAngle (m : ℕ) := Box.wave (2*m) 3 1

theorem adjacent {s : Fin (2*m) → Bool} (ho : Oriented s) :
    component s cos * cos (stepAngle m) + component s sin * sin (stepAngle m) ≤
      component s cos ∧
    component s cos * cos (stepAngle m) - component s sin * sin (stepAngle m) ≤
      component s cos := by
  have hm := NeZero.pos m
  have hp := ho 1
  have hm' := ho (-1)
  have hone : (1 : Fin (2*m)).val = 1 := by
    rw [← Nat.cast_one, Fin.val_natCast, Nat.mod_eq_of_lt (by omega : 1 < 2*m)]
  rw [component_shift, hone, Nat.cast_one] at hp
  have hneg : (-1 : Fin (2*m)) = (0 : Fin (2*m)).rev := by rw [rev_slot]; simp
  rw [component_shift, hneg, Fin.val_rev, Fin.val_zero, zero_add, Nat.cast_sub (by omega),
    wave_sub, Nat.cast_one, wave_end (by omega : 0 < 2*m), Real.cos_nat_mul_two_pi_sub,
    Real.sin_nat_mul_two_pi_sub, mul_neg, ← sub_eq_add_neg] at hm'
  exact ⟨hp, hm'⟩

theorem half_power (s : Fin (2*m) → Bool) :
    (m : ℝ)^2 * Box.power (sigma s) 3 = component s cos ^ 2 + component s sin ^ 2 := by
  have hm := NeZero.pos m
  unfold Box.power component
  push_cast
  field_simp

/-- The two neighboring projections give a bound with no angular branch choice. -/
theorem Oriented.bound {s : Fin (2*m) → Bool} (h : Oriented s)
    (hc : cos (stepAngle m) < 1) :
    (1 + cos (stepAngle m)) * ((m : ℝ)^2 * Box.power (sigma s) 3) ≤
      2 * component s cos ^ 2 := by
  obtain ⟨hp, hn⟩ := adjacent h
  have hprod := mul_nonneg (sub_nonneg.mpr hp) (sub_nonneg.mpr hn)
  rw [half_power]
  apply (mul_le_mul_iff_right₀ (sub_pos.mpr hc)).mp
  linear_combination hprod -
    (component s sin ^ 2) * Real.sin_sq_add_cos_sq (stepAngle m)

theorem half_cos (i : Fin (2*m)) :
    cos (wave (2*m) 3 (i + half m).val) = -cos (wave (2*m) 3 i.val) := by
  have hm := NeZero.pos m
  rw [val_add_half]
  split
  · rw [Nat.cast_add, wave_add, wave_half hm, Real.cos_add_nat_mul_pi]
    norm_num
  · rw [Nat.cast_sub (by omega), wave_sub, wave_half hm, Real.cos_sub_nat_mul_pi]
    norm_num

theorem component_word (m : ℕ) [NeZero m] (x : ℕ) :
    component (word m x) cos =
      ∑ i ∈ range m, Real.cos (wave (2*m) 3 i) * (sgn x i : ℝ) := by
  rw [component, sum_half _ (by
    intro i
    rw [half_cos, sigma_anti (anti_word m x), neg_mul_neg]), mul_div_cancel_left₀ _ (by norm_num)]
  refine sum_congr rfl fun i hi => ?_
  have hi' := mem_range.mp hi
  rw [sigma_sgn x hi', Fin.val_natCast, Nat.mod_eq_of_lt (by omega : i < 2*m)]

theorem projection_error {scale : ℕ} {t : Grid.Tables}
    (ht : Grid.tablesCheck (2*m) scale t = true) (x : ℕ) :
    |(projection m t x : ℝ) - Grid.unit * component (word m x) cos| ≤ m := by
  have hm := NeZero.pos m
  rw [projection, Grid.total_eq, component_word, mul_sum, ← sum_sub_distrib]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _i ∈ range m, (1 : ℝ) := by
      refine sum_le_sum fun i _ => ?_
      have h := (Grid.tablesCheck_sound ht (Nat.mod_lt (3*i) (by omega))).2
      rw [Int.cast_mul, Grid.cos_wave (by omega : 0 < 2*m) 3 i,
        ← mul_assoc, ← sub_mul, abs_mul, abs_sgn, mul_one]
      exact h
    _ = (m : ℝ) := by simp

end Erdos1045.Filters.Local
