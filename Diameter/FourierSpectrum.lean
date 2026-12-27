module

public import Diameter.FourierEdge

/-!
# Two spectral decompositions of the chord field

For a fixed frequency of the initial vertex, the difference between the real
and imaginary energies is diagonal in the two corresponding edge components.
Their sum is diagonal in the complex edge coefficients at opposite frequencies.
-/

@[expose] public section

noncomputable section

open Finset
open scoped ComplexConjugate

namespace Erdos1045.Spectral

/-- The signed quadratic multiplier on the edge grid. -/
def g (n l : ℕ) : ℝ :=
  if 2 ≤ l ∧ l + 2 ≤ n then
    ((l : ℝ) - 1) * (n - (l : ℝ) - 1) / (n * u n (l + 1) * u n (l - 1))
  else 0

/-- The positive energy multiplier, indexed by vertex frequency. -/
def b (n k : ℕ) : ℝ := (k : ℝ) * (n - (k : ℝ)) / (n * u n k ^ 2)

theorem g_pos {n l : ℕ} (hl : 2 ≤ l) (hn : l + 2 ≤ n) : 0 < g n l := by
  have h₁ : (1 : ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have h₂ : (l : ℝ) + 1 < n := by exact_mod_cast (show l + 1 < n by omega)
  have h₃ : 0 < n := by omega
  have h₄ := u_pos (by omega : 0 < l + 1) (by omega : l + 1 < n)
  have h₅ := u_pos (by omega : 0 < l - 1) (by omega : l - 1 < n)
  rw [g, ite_eq_left ⟨hl, hn⟩]
  exact div_pos (mul_pos (sub_pos.mpr h₁) (by linarith)) (by positivity)

theorem g_nonneg (n l : ℕ) : 0 ≤ g n l := by
  by_cases h : 2 ≤ l ∧ l + 2 ≤ n
  · exact (g_pos h.1 h.2).le
  rw [g, ite_eq_right h]

@[simp] theorem g_zero (n : ℕ) : g n 0 = 0 := by simp [g]
@[simp] theorem g_one (n : ℕ) : g n 1 = 0 := by simp [g]

theorem g_reflect {n l : ℕ} [NeZero n] (hl : l ≤ n) : g n (n - l) = g n l := by
  by_cases h : 2 ≤ l ∧ l + 2 ≤ n
  · have h' : 2 ≤ n - l ∧ n - l + 2 ≤ n := by omega
    rw [g, g, ite_eq_left h', ite_eq_left h, Nat.cast_sub hl,
      show n - l + 1 = n - (l - 1) by omega,
      show n - l - 1 = n - (l + 1) by omega,
      u_reflect (by omega), u_reflect (by omega)]
    ring
  have h' : ¬(2 ≤ n - l ∧ n - l + 2 ≤ n) := by omega
  rw [g, g, ite_eq_right h', ite_eq_right h]

variable {n : ℕ} [NeZero n]

/-- Complex spectral mass at a frequency, before the factor n/2. -/
def modeMass (z : ZMod n → ℂ) (l : ZMod n) : ℝ :=
  ∑ a ∈ univ.erase (0 : ZMod n), ‖hat (chord z a) l‖ ^ 2

def modeX (z : ZMod n → ℂ) (l : ZMod n) : ℝ :=
  (n : ℝ) / 2 * ∑ a ∈ univ.erase (0 : ZMod n), ‖reHat (chord z a) l‖ ^ 2

def modeI (z : ZMod n → ℂ) (l : ZMod n) : ℝ :=
  (n : ℝ) / 2 * ∑ a ∈ univ.erase (0 : ZMod n), ‖imHat (chord z a) l‖ ^ 2

def realEnergy (z : ZMod n → ℂ) : ℝ := (∑ a, ∑ i, (chord z a i).re ^ 2) / 2

def imagEnergy (z : ZMod n → ℂ) : ℝ := (∑ a, ∑ i, (chord z a i).im ^ 2) / 2

theorem modeX_nonneg (z : ZMod n → ℂ) (l : ZMod n) : 0 ≤ modeX z l := by
  unfold modeX
  positivity

theorem modeI_nonneg (z : ZMod n → ℂ) (l : ZMod n) : 0 ≤ modeI z l := by
  unfold modeI
  positivity

theorem modeX_neg (z : ZMod n → ℂ) (l : ZMod n) : modeX z (-l) = modeX z l := by
  simp only [modeX, reHat_neg, RCLike.norm_conj]

theorem modeI_neg (z : ZMod n → ℂ) (l : ZMod n) : modeI z (-l) = modeI z l := by
  simp only [modeI, imHat_neg, RCLike.norm_conj]

theorem sum_modeX (z : ZMod n → ℂ) : ∑ l, modeX z l = realEnergy z := by
  unfold modeX realEnergy
  rw [← mul_sum, sum_comm, ← sum_erase_add _ _ (mem_univ (0 : ZMod n))]
  simp only [chord_zero, Complex.zero_re, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, add_zero]
  rw [div_mul_eq_mul_div, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  simpa only [reHat, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (parseval (fun i ↦ ((chord z a i).re : ℂ))).symm

theorem sum_modeI (z : ZMod n → ℂ) : ∑ l, modeI z l = imagEnergy z := by
  unfold modeI imagEnergy
  rw [← mul_sum, sum_comm, ← sum_erase_add _ _ (mem_univ (0 : ZMod n))]
  simp only [chord_zero, Complex.zero_im, zero_pow (by decide : 2 ≠ 0),
    sum_const_zero, add_zero]
  rw [div_mul_eq_mul_div, mul_sum]
  congr 1
  refine sum_congr rfl fun a _ ↦ ?_
  simpa only [imHat, Complex.norm_real, Real.norm_eq_abs, sq_abs] using
    (parseval (fun i ↦ ((chord z a i).im : ℂ))).symm

theorem real_add_imag_energy (z : ZMod n → ℂ) : realEnergy z + imagEnergy z = energy z := by
  simp only [realEnergy, imagEnergy, energy, Complex.sq_norm, Complex.normSq_apply,
    sum_add_distrib, add_div]
  simp only [pow_two]

theorem modeX_add_modeI (z : ZMod n → ℂ) (l : ZMod n) :
    modeX z l + modeI z l = (n : ℝ) / 4 * (modeMass z l + modeMass z (-l)) := by
  unfold modeX modeI modeMass
  rw [← mul_add, ← sum_add_distrib, ← sum_add_distrib, mul_sum, mul_sum]
  refine sum_congr rfl fun a _ ↦ ?_
  rw [norm_hat_opposite]
  ring

theorem modeMass_eq (z : ZMod n → ℂ) (l : ZMod n) :
    modeMass z l = ((l + 1).val : ℝ) * (n - ((l + 1).val : ℝ)) * ‖hat z (l + 1)‖ ^ 2 := by
  unfold modeMass
  rw [← sum_norm_D_sq (l + 1).val_lt.le, sum_mul]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [hat_chord z (mem_erase.mp ha).1, norm_mul, mul_pow, mul_comm]

theorem modeMass_eq_edge (z : ZMod n → ℂ) {l : ZMod n} (hl : l.val + 1 < n) :
    modeMass z l = (n : ℝ) * b n (l.val + 1) * ‖hat (chord z 1) l‖ ^ 2 := by
  have hu := (u_pos (by omega) hl).ne'
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  rw [modeMass_eq, hat_chord z (one_ne_zero_of_lt (by omega)), val_add_one hl,
    norm_mul, norm_D_edge hl, b]
  field_simp

theorem modeMass_neg_one (z : ZMod n → ℂ) : modeMass z (-1) = 0 := by
  simp [modeMass_eq]

theorem mode_sub_eq (z : ZMod n → ℂ) (l : ZMod n) :
    modeX z l - modeI z l = (n : ℝ) / 2 *
      (∑ a ∈ univ.erase (0 : ZMod n), hat (chord z a) l * hat (chord z a) (-l)).re := by
  simp only [modeX, modeI, Complex.re_sum, hat_mul_opposite_re, sum_sub_distrib, mul_sub]

/-- Product formula before passage to edge coordinates. -/
theorem sum_hat_chord_mul_opposite (z : ZMod n → ℂ) {l : ZMod n}
    (hl : 2 ≤ l.val) (hn : l.val + 2 ≤ n) :
    ∑ a ∈ univ.erase (0 : ZMod n), hat (chord z a) l * hat (chord z a) (-l) =
      hat z (l + 1) * hat z (-l + 1) *
        (-((l.val : ℂ) - 1) * (n - (l.val : ℂ) - 1)) := by
  have hd := sum_D_mul_D_nonzero
    (show l.val + 1 + (n - l.val + 1) = n + 2 by omega) (by omega) (by omega)
  have h' : -((l.val : ℂ) - 1) * (n - (l.val : ℂ) - 1) =
      -(((l.val + 1 : ℕ) : ℂ) - 2) * (n - ((l.val + 1 : ℕ) : ℂ)) := by
    push_cast
    ring
  rw [h', ← hd, mul_sum]
  refine sum_congr rfl fun a ha ↦ ?_
  rw [hat_chord z (mem_erase.mp ha).1, hat_chord z (mem_erase.mp ha).1,
    val_add_one (by omega), val_neg_add_one hl, mul_mul_mul_comm]

theorem edge_hat_mul_opposite (z : ZMod n → ℂ) {l : ZMod n}
    (hl : 2 ≤ l.val) (hn : l.val + 2 ≤ n) :
    hat (chord z 1) l * hat (chord z 1) (-l) =
      hat z (l + 1) * hat z (-l + 1) *
        -((u n (l.val + 1) * u n (l.val - 1) : ℝ) : ℂ) := by
  have h1 := one_ne_zero_of_lt (by omega : 1 < n)
  rw [hat_chord z h1, hat_chord z h1, val_add_one (by omega), val_neg_add_one hl,
    mul_mul_mul_comm, D_edge_mul_opposite (by omega) (by omega) (by omega)]

theorem eq_one_or_neg_one {l : ZMod n} (hl : l ≠ 0)
    (h : ¬(2 ≤ l.val ∧ l.val + 2 ≤ n)) : l = 1 ∨ l = -1 := by
  have hz := mt (ZMod.val_eq_zero l).mp hl
  have := l.val_lt
  rcases (by omega : l.val = 1 ∨ l.val + 1 = n) with he | he
  · left
    rw [← ZMod.natCast_zmod_val l, he, Nat.cast_one]
  · right
    have e : l + 1 = 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val, ZMod.natCast_self] using
        congrArg (Nat.cast : ℕ → ZMod n) he
    exact eq_neg_of_add_eq_zero_left e

/-- Exact sum of opposite modes on all nonzero offsets. -/
theorem sum_hat_chord_mul_opposite_edge (z : ZMod n → ℂ) {l : ZMod n} (hl : l ≠ 0) :
    ∑ a ∈ univ.erase (0 : ZMod n), hat (chord z a) l * hat (chord z a) (-l) =
      ((n * g n l.val : ℝ) : ℂ) * (hat (chord z 1) l * hat (chord z 1) (-l)) := by
  by_cases h : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · have hu : (u n (l.val + 1) : ℂ) ≠ 0 := by
      exact_mod_cast (u_pos (by omega : 0 < l.val + 1) (by omega : l.val + 1 < n)).ne'
    have hv : (u n (l.val - 1) : ℂ) ≠ 0 := by
      exact_mod_cast (u_pos (by omega : 0 < l.val - 1) (by omega : l.val - 1 < n)).ne'
    have hn : (n : ℂ) ≠ 0 := NeZero.ne _
    rw [sum_hat_chord_mul_opposite z h.1 h.2, edge_hat_mul_opposite z h.1 h.2,
      g, ite_eq_left h]
    push_cast
    field_simp
  rw [g, ite_eq_right h, mul_zero, Complex.ofReal_zero, zero_mul]
  refine sum_eq_zero fun a ha ↦ ?_
  rcases eq_one_or_neg_one hl h with h₁ | h₁
  · rw [h₁, hat_chord_neg_one z (mem_erase.mp ha).1, mul_zero]
  · rw [h₁, hat_chord_neg_one z (mem_erase.mp ha).1, zero_mul]

/-- The signed spectral identity at every nonzero frequency. -/
theorem modeI_sub_modeX (z : ZMod n → ℂ) {l : ZMod n} (hl : l ≠ 0) :
    modeI z l - modeX z l =
      (n : ℝ) ^ 2 / 2 * g n l.val *
        (‖imHat (chord z 1) l‖ ^ 2 - ‖reHat (chord z 1) l‖ ^ 2) := by
  rw [← neg_sub, mode_sub_eq, sum_hat_chord_mul_opposite_edge z hl,
    Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
    hat_mul_opposite_re]
  ring

theorem modeI_sub_modeX_zero (z : ZMod n → ℂ) :
    modeI z 0 - modeX z 0 = -((n : ℝ) * (n - (1 : ℝ)) / 2) * (hat z 1 ^ 2).re := by
  have h : (∑ a ∈ univ.erase (0 : ZMod n), hat (chord z a) 0 * hat (chord z a) (-0)) =
      ∑ _a ∈ univ.erase (0 : ZMod n), hat z 1 ^ 2 := by
    refine sum_congr rfl fun a ha ↦ ?_
    rw [neg_zero, hat_chord_zero z (mem_erase.mp ha).1, pow_two]
  rw [← neg_sub, mode_sub_eq, h, Complex.re_sum, sum_const, nsmul_eq_mul,
    card_erase_of_mem (mem_univ _), card_univ, ZMod.card, Nat.cast_sub (NeZero.one_le),
    Nat.cast_one]
  ring

/-- All nonzero frequencies plus the explicit mean term. -/
theorem signed_energy_eq_sum (z : ZMod n → ℂ) :
    imagEnergy z - realEnergy z =
      -((n : ℝ) * (n - (1 : ℝ)) / 2) * (hat z 1 ^ 2).re +
      (n : ℝ) ^ 2 / 2 * ∑ l : ZMod n, g n l.val *
        (‖imHat (chord z 1) l‖ ^ 2 - ‖reHat (chord z 1) l‖ ^ 2) := by
  rw [← sum_modeI, ← sum_modeX, ← sum_sub_distrib,
    ← sum_erase_add _ _ (mem_univ (0 : ZMod n)), modeI_sub_modeX_zero, add_comm]
  congr 1
  rw [← sum_erase_add _ (fun l : ZMod n ↦ g n l.val *
      (‖imHat (chord z 1) l‖ ^ 2 - ‖reHat (chord z 1) l‖ ^ 2)) (mem_univ 0)]
  rw [ZMod.val_zero, g_zero, zero_mul, add_zero, mul_sum]
  refine sum_congr rfl fun l hl ↦ ?_
  rw [modeI_sub_modeX z (mem_erase.mp hl).1, mul_assoc]

/-- The quadratic edge energy on a real field, using the full multiplier.
On antiperiodic fields only the odd frequencies contribute. -/
def V (f : ZMod n → ℝ) : ℝ :=
  (∑ l : ZMod n, g n l.val * ‖hat (fun i ↦ (f i : ℂ)) l‖ ^ 2) / 2

theorem V_nonneg (f : ZMod n → ℝ) : 0 ≤ V f :=
  div_nonneg (sum_nonneg fun _ _ ↦ mul_nonneg (g_nonneg _ _) (sq_nonneg _)) (by norm_num)

theorem V_congr (f h : ZMod n → ℝ)
    (he : ∀ l : ZMod n, 2 ≤ l.val → l.val + 2 ≤ n →
        hat (fun i ↦ (f i : ℂ)) l = hat (fun i ↦ (h i : ℂ)) l) :
    V f = V h := by
  unfold V
  congr 1
  refine sum_congr rfl fun l _ ↦ ?_
  by_cases hl : 2 ≤ l.val ∧ l.val + 2 ≤ n
  · rw [he l hl.1 hl.2]
  rw [g, ite_eq_right hl, zero_mul, zero_mul]

/-- The signed chord energy in edge coordinates for the center field. -/
theorem center_energy (C : ZMod n → ℂ) (p q : ZMod n → ℝ) (hc : hat C 1 = 0)
    (hp : ∀ i, (chord C 1 i).re = p i / n)
    (hq : ∀ i, (chord C 1 i).im = -q i / n) :
    imagEnergy C - realEnergy C = V q - V p := by
  have hn : (n : ℝ) ≠ 0 := NeZero.ne _
  have hN : ‖(n : ℂ)‖ = n := by simp
  have he (l : ZMod n) : reHat (chord C 1) l =
      hat (fun i ↦ (p i : ℂ)) l * (n : ℂ)⁻¹ := by
    rw [← hat_mul_const, reHat]
    congr 1
    funext i
    rw [hp, Complex.ofReal_div, Complex.ofReal_natCast, div_eq_mul_inv]
  have hi (l : ZMod n) : imHat (chord C 1) l =
      hat (fun i ↦ (q i : ℂ)) l * -(n : ℂ)⁻¹ := by
    rw [← hat_mul_const, imHat]
    congr 1
    funext i
    rw [hq, Complex.ofReal_div, Complex.ofReal_neg, Complex.ofReal_natCast,
      div_eq_mul_inv, neg_mul, mul_neg]
  rw [signed_energy_eq_sum, hc, zero_pow (by decide : 2 ≠ 0), Complex.zero_re,
    mul_zero, zero_add, V, V, ← sub_div, ← sum_sub_distrib, sum_div, mul_sum]
  refine sum_congr rfl fun l _ ↦ ?_
  rw [he, hi, norm_mul, norm_mul, norm_neg, norm_inv, hN]
  field_simp

theorem center_energy_split (C : ZMod n → ℂ) (p q v : ZMod n → ℝ) (hc : hat C 1 = 0)
    (hp : ∀ i, (chord C 1 i).re = p i / n)
    (hq : ∀ i, (chord C 1 i).im = -q i / n)
    (hvp : ∀ l : ZMod n, 2 ≤ l.val → l.val + 2 ≤ n →
      hat (fun i ↦ (p i : ℂ)) l = hat (fun i ↦ (v i : ℂ)) l) :
    imagEnergy C - realEnergy C = V q - V v := by
  rw [center_energy C p q hc hp hq, V_congr p v hvp]

end Erdos1045.Spectral
