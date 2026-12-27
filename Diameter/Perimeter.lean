module

public import Diameter.Defs
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Algebra.Group.Fin.Basic
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset
open scoped Fin.NatCast

/-- Entropy of a single positive chord ratio. -/
def phi (x : ℝ) : ℝ := x - 1 - log x

theorem phi_nonneg {x : ℝ} (hx : 0 < x) : 0 ≤ phi x :=
  sub_nonneg.mpr (Real.log_le_sub_one_of_pos hx)

theorem phi_antitone {x y : ℝ} (hx : 0 < x) (hxy : x ≤ y) (hy : y ≤ 1) :
    phi y ≤ phi x := by
  have hy' := hx.trans_le hxy
  have h := log_le_sub_one_of_pos (div_pos hx hy')
  rw [Real.log_div hx.ne' hy'.ne'] at h
  have h' : x / y - 1 ≤ x - y := by
    rw [sub_le_iff_le_add, div_le_iff₀ hy']
    nlinarith [mul_nonneg (sub_nonneg.mpr hxy) (sub_nonneg.mpr hy)]
  unfold phi
  linarith

/-- Angle of an offset in the reference polygon, measured as half a central angle. -/
def angle (n k : ℕ) : ℝ := π * k / n

def weight (n k : ℕ) : ℝ := if 2 * k = n then 1 / 2 else 1

theorem weight_pos (n k : ℕ) : 0 < weight n k := by
  unfold weight
  split <;> norm_num

theorem angle_add (n b l : ℕ) : angle n (b + l) = angle n b + angle n l := by
  unfold angle
  rw [Nat.cast_add, mul_add, add_div]

variable {n : ℕ} [NeZero n]

theorem angle_pos {k : ℕ} (hk : 0 < k) : 0 < angle n k := by
  have hn := NeZero.pos n
  unfold angle
  positivity

theorem angle_le {k : ℕ} (hk : k ≤ n / 2) : angle n k ≤ π / 2 := by
  have hn : 0 < (n : ℝ) := by exact_mod_cast NeZero.pos n
  have h : (k : ℝ) * 2 ≤ n := by exact_mod_cast (Nat.le_div_iff_mul_le (by decide : 0 < 2)).mp hk
  unfold angle
  rw [div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

theorem sin_angle_pos {k : ℕ} (hk : 0 < k) (hk' : k ≤ n / 2) :
    0 < sin (angle n k) :=
  Real.sin_pos_of_pos_of_lt_pi (angle_pos hk)
    ((angle_le hk').trans_lt (by linarith [Real.pi_pos]))

/-- Chord ratio at a fixed comparison radius. -/
def X (z : Fin n → ℂ) (R : ℝ) (k : ℕ) (i : Fin n) : ℝ :=
  ‖z (i + (k : Fin n)) - z i‖ / (2 * R * sin (angle n k))

def Y (z : Fin n → ℂ) (R : ℝ) (k : ℕ) : ℝ := ∑ i, (X z R k i - 1)

def V (z : Fin n → ℂ) (R : ℝ) (k : ℕ) : ℝ := ∑ i, phi (X z R k i)

theorem X_pos {z : Fin n → ℂ} (hz : Function.Injective z) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ n / 2) (i : Fin n) : 0 < X z R k i := by
  have hn := NeZero.pos n
  have hkn : k < n := by omega
  have hne : (k : Fin n) ≠ 0 := by
    intro heq
    have hval := congrArg Fin.val heq
    simp only [Fin.val_natCast, Nat.mod_eq_of_lt hkn, Fin.val_zero] at hval
    omega
  have hd : z (i + (k : Fin n)) ≠ z i := hz.ne (by simpa using hne)
  exact div_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hd))
    (mul_pos (by positivity) (sin_angle_pos hk hk'))

theorem V_nonneg {z : Fin n → ℂ} (hz : Function.Injective z) {R : ℝ} (hR : 0 < R)
    {k : ℕ} (hk : 0 < k) (hk' : k ≤ n / 2) : 0 ≤ V z R k :=
  sum_nonneg fun i _ => phi_nonneg (X_pos hz hR hk hk' i)

theorem log_sum_eq (z : Fin n → ℂ) (R : ℝ) (k : ℕ) :
    (∑ i, log (X z R k i)) = Y z R k - V z R k := by
  unfold Y V phi
  rw [← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

end Erdos1045.Perimeter
