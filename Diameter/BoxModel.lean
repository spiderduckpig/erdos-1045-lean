module

public import Diameter.Defs
public import Diameter.Box
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Positivity

@[expose] public section

noncomputable section

namespace Erdos1045.Box

open Real

def amplitude (n : ℕ) : ℝ := (n : ℝ) * tan (π / (2 * (n : ℝ)))

def active (n l : ℕ) : Prop := Odd l ∧ 3 ≤ l ∧ l + 3 ≤ n

instance (n l : ℕ) : Decidable (active n l) := by
  unfold active
  infer_instance

def angle (n l : ℕ) : ℝ := (l : ℝ) * π / n

def gamma (n l : ℕ) : ℝ :=
  if active n l then
    ((l : ℝ) - 1) * ((n : ℝ) - l - 1) * sin (π / n) ^ 2 /
      ((n : ℝ) * sin (angle n (l - 1)) * sin (angle n (l + 1)))
  else 0

def wave (n l : ℕ) (j : ℤ) : ℝ := 2 * angle n l * (j : ℝ)

/-- Cosine kernel on the cyclic grid, evaluated on integer representatives. -/
def kernel (n : ℕ) (j : ℤ) : ℝ :=
  ∑ l : Fin n, gamma n l.val / 2 * cos (wave n l.val j)

def matrix (n : ℕ) (i j : Fin n) : ℝ :=
  kernel n ((i.val : ℤ) - j.val) / (n : ℝ) ^ 2

def V {n : ℕ} (f : Fin n → ℝ) : ℝ := energy (matrix n) f

def T {n : ℕ} (f : Fin n → ℝ) (i : Fin n) : ℝ :=
  2 * (n : ℝ) * potential (matrix n) f i

def field {n : ℕ} (s : Fin n → Bool) (i : Fin n) : ℝ :=
  if s i then amplitude n else -amplitude n

def score {n : ℕ} (s : Fin n → Bool) : ℝ := V (field s)

theorem field_sign {n : ℕ} (s : Fin n → Bool) : IsSign (amplitude n) (field s) := by
  intro i
  unfold field
  split <;> simp

theorem amplitude_pos {n : ℕ} (hn : 2 ≤ n) : 0 < amplitude n := by
  have hn' : 1 < (n : ℝ) := by exact_mod_cast (show 1 < n by omega)
  have hp : (0 : ℝ) < n := by linarith
  apply mul_pos hp
  apply tan_pos_of_pos_of_lt_pi_div_two (by positivity)
  rw [div_lt_iff₀ (by positivity : (0 : ℝ) < 2 * n)]
  nlinarith [mul_lt_mul_of_pos_left hn' pi_pos]

theorem sin_angle_pos {n l : ℕ} (hl : 0 < l) (hln : l < n) : 0 < sin (angle n l) := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h : (l : ℝ) < n := by exact_mod_cast hln
  unfold angle
  apply sin_pos_of_pos_of_lt_pi (by positivity)
  rw [div_lt_iff₀ hn, mul_comm π]
  exact mul_lt_mul_of_pos_right h pi_pos

theorem gamma_pos {n l : ℕ} (h : active n l) : 0 < gamma n l := by
  rw [gamma, ite_eq_left h]
  obtain ⟨_, h₁, h₂⟩ := h
  have hl : 3 ≤ (l : ℝ) := by exact_mod_cast h₁
  have hn : (l : ℝ) + 3 ≤ n := by exact_mod_cast h₂
  have hp : (0 : ℝ) < n := by linarith
  have hleft : 0 < (l : ℝ) - 1 := by linarith
  have hright : 0 < (n : ℝ) - l - 1 := by linarith
  have ha : 0 < sin (π / n) := by
    simpa [angle] using sin_angle_pos (n := n) (l := 1) (by omega) (by omega)
  have hb : 0 < sin (angle n (l - 1)) := sin_angle_pos (by omega) (by omega)
  have hc : 0 < sin (angle n (l + 1)) := sin_angle_pos (by omega) (by omega)
  positivity

theorem gamma_nonneg (n l : ℕ) : 0 ≤ gamma n l := by
  by_cases h : active n l
  · exact (gamma_pos h).le
  · simp [gamma, h]

theorem kernel_neg (n : ℕ) (j : ℤ) : kernel n (-j) = kernel n j := by
  simp [kernel, wave, mul_neg, cos_neg]

theorem kernel_zero_pos {n : ℕ} (hn : 6 ≤ n) : 0 < kernel n 0 := by
  simp only [kernel, wave, Int.cast_zero, mul_zero, cos_zero, mul_one]
  apply Finset.sum_pos'
  · exact fun i _ => div_nonneg (gamma_nonneg _ _) (by norm_num)
  · refine ⟨⟨3, by omega⟩, Finset.mem_univ _, ?_⟩
    exact div_pos (gamma_pos ⟨⟨1, rfl⟩, by norm_num, hn⟩) (by norm_num)

theorem matrix_symmetric (n : ℕ) : Symmetric (matrix n) := by
  intro i j
  unfold matrix
  rw [← neg_sub (b := (i.val : ℤ)) (a := (j.val : ℤ)), kernel_neg]

theorem matrix_diag_pos {n : ℕ} (hn : 6 ≤ n) (i : Fin n) : 0 < matrix n i i := by
  unfold matrix
  rw [sub_self]
  have hp : 0 < n := by omega
  exact div_pos (kernel_zero_pos hn) (by positivity)

theorem wave_sub (n l : ℕ) (i j : ℤ) :
    wave n l (i - j) = wave n l i - wave n l j := by
  simp [wave, mul_sub]

theorem wave_half {m : ℕ} (hm : 0 < m) (l : ℕ) :
    wave (2 * m) l m = (l : ℝ) * π := by
  have hp : (0 : ℝ) < m := by exact_mod_cast hm
  unfold wave angle
  push_cast
  field_simp

theorem kernel_antiperiodic {m : ℕ} (hm : 0 < m) (j : ℤ) :
    kernel (2 * m) (j + m) = -kernel (2 * m) j := by
  rw [kernel, kernel, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun l _ => ?_
  by_cases h : active (2 * m) l.val
  · have hw : wave (2 * m) l.val (j + m) =
        wave (2 * m) l.val j + (l.val : ℝ) * π := by
      rw [← wave_half hm l.val]
      simp [wave, mul_add]
    rw [hw, cos_add_nat_mul_pi, h.1.neg_one_pow, neg_one_mul, mul_neg]
  · simp [gamma, h]

theorem kernel_periodic {m : ℕ} (hm : 0 < m) (j : ℤ) :
    kernel (2 * m) (j + (↑(2 * m : ℕ) : ℤ)) = kernel (2 * m) j := by
  rw [show j + (↑(2 * m : ℕ) : ℤ) = j + m + m by omega,
    kernel_antiperiodic hm, kernel_antiperiodic hm, neg_neg]

end Erdos1045.Box
