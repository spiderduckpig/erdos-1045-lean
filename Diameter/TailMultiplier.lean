module

public import Diameter.Defs
public import Diameter.BoxModel
public import Diameter.FourierBounds
public import Diameter.TailVariation

/-!
# Bounds for the finite-grid multipliers of the cosine kernel
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Tail

open Spectral

variable {n l : ℕ}

theorem gamma_active (ha : Box.active n l) : Box.gamma n l = g n l := by
  have hl := ha.2.1
  have hn := ha.2.2
  rw [Box.gamma, ite_eq_left ha, g, ite_eq_left (by constructor <;> omega)]
  unfold Box.angle u sine
  rw [mul_comm ((l - 1 : ℕ) : ℝ) Real.pi, mul_comm ((l + 1 : ℕ) : ℝ) Real.pi,
    Nat.cast_one, mul_one]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv, pow_two]
  ring

theorem gamma_upper (ha : Box.active n l) :
    Box.gamma n l ≤ n / (((l : ℝ) + 1) * (n - (l : ℝ) + 1)) := by
  have hl := ha.2.1
  have hn := ha.2.2
  rw [gamma_active ha]
  exact g_upper (by omega) (by omega)

theorem gamma_small (hn : 10000 ≤ n) (l : ℕ) : Box.gamma n l ≤ 0.251 := by
  by_cases ha : Box.active n l
  · have hl : (3 : ℝ) ≤ l := by exact_mod_cast ha.2.1
    have hk : (l : ℝ) + 3 ≤ n := by exact_mod_cast ha.2.2
    have hn' : (10000 : ℝ) ≤ n := by exact_mod_cast hn
    have hp : 0 < (n : ℝ) - l + 1 := by linarith
    refine (gamma_upper ha).trans ?_
    rw [div_le_iff₀ (by positivity)]
    linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hk), hn']
  · rw [Box.gamma, ite_eq_right ha]
    norm_num

theorem active_reflect (he : Even n) (hl : l ≤ n) :
    Box.active n (n - l) ↔ Box.active n l := by
  obtain ⟨m, rfl⟩ := he
  simp only [Box.active, Nat.odd_iff]
  omega

theorem gamma_reflect [NeZero n] (he : Even n) (hl : l ≤ n) :
    Box.gamma n (n - l) = Box.gamma n l := by
  by_cases ha : Box.active n l
  · rw [gamma_active ((active_reflect he hl).mpr ha), gamma_active ha, g_reflect hl]
  simp only [Box.gamma, active_reflect he hl, ite_eq_right ha]

variable [NeZero n]

theorem gamma_neg (he : Even n) (k : ZMod n) :
    Box.gamma n (-k).val = Box.gamma n k.val := by
  by_cases hz : k = 0
  · rw [hz, neg_zero]
  let : NeZero k := ⟨hz⟩
  rw [ZMod.val_neg_of_ne_zero k, gamma_reflect he k.val_lt.le]

theorem gamma_difference (k : ZMod n) :
    sine n k.val * Box.gamma n k.val ≤ 4 * (n : ℝ)⁻¹ := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  by_cases ha : Box.active n k.val
  · have hk : (k.val : ℝ) < n := by exact_mod_cast k.val_lt
    have hd : 0 < (n : ℝ) - k.val + 1 := by linarith
    have ht := mul_le_mul (sine_weight k) (gamma_upper ha) (Box.gamma_nonneg _ _)
      (by have := sub_pos.mpr hk; positivity)
    refine ht.trans ?_
    field_simp
    linarith only [hn]
  rw [Box.gamma, ite_eq_right ha, mul_zero]
  positivity

end Erdos1045.Tail
