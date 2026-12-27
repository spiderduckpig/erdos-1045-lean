module

public import Diameter.Perimeter
public import Mathlib.Algebra.BigOperators.Intervals
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Analysis.Complex.Trigonometric

@[expose] public section

noncomputable section

namespace Erdos1045.Perimeter

open Real Finset
open scoped Fin.NatCast ComplexConjugate

variable {n : ℕ} [NeZero n]

def chord (z : Fin n → ℂ) (k : ℕ) (i : Fin n) : ℂ := z (i + (k : Fin n)) - z i

theorem chord_add (z : Fin n → ℂ) (b l : ℕ) (i : Fin n) :
    chord z b i + chord z l (i + (b : Fin n)) = chord z (b + l) i := by
  unfold chord
  rw [Nat.cast_add, add_assoc]
  ring

def unitDir (v : ℝ) : ℂ := Complex.exp ((v : ℂ) * Complex.I)

theorem unitDir_norm (v : ℝ) : ‖unitDir v‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I _

theorem unitDir_two_pi (v : ℝ) : unitDir (v + 2 * π) = unitDir v := by
  unfold unitDir
  push_cast
  rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]

theorem unitDir_add_norm {u v : ℝ} (h : (v - u) / 2 ∈ Set.Icc 0 (π / 2)) :
    ‖unitDir u + unitDir v‖ = 2 * cos ((v - u) / 2) := by
  have hcos : 0 ≤ cos ((v - u) / 2) :=
    cos_nonneg_of_mem_Icc ⟨by linarith [h.1, pi_pos], h.2⟩
  have he : unitDir u + unitDir v =
      unitDir ((v + u) / 2) * ((2 * cos ((v - u) / 2) : ℝ) : ℂ) := by
    unfold unitDir
    rw [Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.ofReal_cos, Complex.two_cos,
      mul_add, ← Complex.exp_add, ← Complex.exp_add, add_comm]
    congr 2 <;> push_cast <;> ring
  rw [he, norm_mul, unitDir_norm, one_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg (by norm_num) hcos)]

def proj (u d : ℂ) : ℝ := (d * conj u).re

theorem proj_add_left (u v d : ℂ) : proj (u + v) d = proj u d + proj v d := by
  simp only [proj, map_add, mul_add, Complex.add_re]

theorem proj_add_right (u c d : ℂ) : proj u (c + d) = proj u c + proj u d := by
  simp only [proj, add_mul, Complex.add_re]

theorem proj_le (u d : ℂ) : proj u d ≤ ‖d‖ * ‖u‖ := by
  simpa only [proj, norm_mul, Complex.norm_conj] using Complex.re_le_norm (d * conj u)

theorem proj_eq {u d : ℂ} (hu : ‖u‖ = 1) (hd : d = (‖d‖ : ℂ) * u) :
    proj u d = ‖d‖ := by
  unfold proj
  conv_lhs => rw [hd, mul_assoc, Complex.mul_conj', hu]
  simp

theorem sum_shift (f : Fin n → ℝ) (j : Fin n) : (∑ i, f (i + j)) = ∑ i, f i :=
  Equiv.sum_comp (Equiv.addRight j) f

/-- Each chord is projected onto the directions of both incident parent chords. -/
theorem paired_identity (z U : Fin n → ℂ) (b l : ℕ)
    (hp : ∀ i, proj (U i) (chord z (l + b) i) = ‖chord z (l + b) i‖) :
    (∑ i, (proj (U i + U (i + (l : Fin n))) (chord z b (i + (l : Fin n))) +
      proj (U (i + (l : Fin n)) + U (i + ((l + b : ℕ) : Fin n)))
        (chord z l (i + ((l + b : ℕ) : Fin n))))) =
      2 * ∑ i, ‖chord z (l + b) i‖ := by
  have h₁ : (∑ i, (proj (U i) (chord z b (i + (l : Fin n))) +
      proj (U (i + ((l + b : ℕ) : Fin n))) (chord z l (i + ((l + b : ℕ) : Fin n))))) =
      ∑ i, ‖chord z (l + b) i‖ := by
    rw [sum_add_distrib, sum_shift (fun i => proj (U i) (chord z l i)), ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [add_comm, ← proj_add_right, chord_add, hp]
  have h₂ : (∑ i, (proj (U (i + (l : Fin n))) (chord z b (i + (l : Fin n))) +
      proj (U (i + (l : Fin n))) (chord z l (i + ((l + b : ℕ) : Fin n))))) =
      ∑ i, ‖chord z (l + b) i‖ := by
    rw [← sum_shift (fun i => ‖chord z (l + b) i‖) (l : Fin n)]
    refine sum_congr rfl fun i _ => ?_
    rw [← proj_add_right, Nat.cast_add, ← add_assoc, chord_add, Nat.add_comm b l, hp]
  simp only [proj_add_left, sum_add_distrib] at h₁ h₂ ⊢
  linarith

def turn (B : ℕ → ℝ) (r : ℕ) (i : Fin n) : ℝ := (B (i.val + r) - B i.val) / 2

theorem sum_turn {B : ℕ → ℝ} (hp : ∀ i, B (i + n) = B i + 2 * π) (r : ℕ) :
    (∑ i : Fin n, turn B r i) = n * angle n r := by
  have h₁ := sum_range_add B r n
  have h₂ := sum_range_add B n r
  rw [Nat.add_comm r n] at h₁
  have h₃ : (∑ i ∈ range r, B (n + i)) = (∑ i ∈ range r, B i) + r * (2 * π) := by
    simp_rw [Nat.add_comm n, hp, sum_add_distrib, sum_const, card_range, nsmul_eq_mul]
  have h₄ : (∑ i ∈ range n, B (i + r)) = ∑ i ∈ range n, B (r + i) := by
    exact sum_congr rfl fun i _ => by rw [Nat.add_comm]
  have hn : (n : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne n
  have h₅ : (n : ℝ) * angle n r = π * r := by unfold angle; field_simp
  unfold turn
  rw [Fin.sum_univ_eq_sum_range (fun i => (B (i + r) - B i) / 2), ← sum_div,
    sum_sub_distrib, h₅]
  linarith

theorem periodic_cast {α : Type*} (f : ℕ → α) (hp : ∀ i, f (i + n) = f i) (i : ℕ) :
    f (i : Fin n).val = f i := by
  have hm (j k : ℕ) : f (j + n * k) = f j := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, hp, ih]
  rw [Fin.val_natCast, ← hm (i % n) (i / n), Nat.mod_add_div]

/-- A one-turn lift of a layer of directed chords. -/
structure Lift (z : Fin n → ℂ) (k : ℕ) (B : ℕ → ℝ) : Prop where
  period : ∀ i, B (i + n) = B i + 2 * π
  diff : ∀ i r, 0 < r → r ≤ k → 0 ≤ B (i+r) - B i ∧ B (i+r) - B i ≤ π
  dir : ∀ i : ℕ, chord z k (i : Fin n) = (‖chord z k (i : Fin n)‖ : ℂ) * unitDir (B i)

variable {z : Fin n → ℂ} {B : ℕ → ℝ} {b l k : ℕ}

theorem Lift.turn_mem (h : Lift z k B) {r : ℕ} (hr : 0 < r) (hrk : r ≤ k) (i : Fin n) :
    turn B r i ∈ Set.Icc 0 (π / 2) := by
  obtain ⟨h₁, h₂⟩ := h.diff i.val r hr hrk
  unfold turn
  constructor <;> linarith

theorem Lift.turn_add (h : Lift z k B) (b l : ℕ) (i : Fin n) :
    turn B l i + turn B b (i + (l : Fin n)) = turn B (l + b) i := by
  have hp (j : ℕ) : B (j + n + b) - B (j + n) = B (j + b) - B j := by
    rw [Nat.add_right_comm, h.period, h.period]
    ring
  have he := periodic_cast (fun j => B (j+b) - B j) hp (i.val + l)
  rw [Nat.cast_add, Fin.cast_val_eq_self] at he
  unfold turn
  rw [he, Nat.add_assoc]
  ring

theorem Lift.dirs (h : Lift z k B) (r : ℕ) (i : Fin n) :
    unitDir (B (i + (r : Fin n)).val) = unitDir (B (i.val + r)) := by
  have hp (j : ℕ) : unitDir (B (j + n)) = unitDir (B j) := by
    rw [h.period, unitDir_two_pi]
  have he := periodic_cast (fun j => unitDir (B j)) hp (i.val + r)
  rwa [Nat.cast_add, Fin.cast_val_eq_self] at he

theorem Lift.norm_sum (h : Lift z k B) {r : ℕ} (hr : 0 < r) (hrk : r ≤ k) (i : Fin n) :
    ‖unitDir (B i.val) + unitDir (B (i + (r : Fin n)).val)‖ = 2 * cos (turn B r i) := by
  rw [h.dirs r i]
  exact unitDir_add_norm (h.turn_mem hr hrk i)

/-- The unnormalized paired projection estimate with both turns at related starts. -/
theorem paired_projection (h : Lift z (l + b) B) (hb : 0 < b) (hl : 0 < l) :
    (∑ i, ‖chord z (l + b) i‖) ≤ ∑ i,
      (‖chord z b (i + (l : Fin n))‖ * cos (turn B l i) +
      ‖chord z l (i + ((l + b : ℕ) : Fin n))‖ * cos (turn B b (i + (l : Fin n)))) := by
  let U (i : Fin n) := unitDir (B i.val)
  have hp (i : Fin n) : proj (U i) (chord z (l + b) i) = ‖chord z (l + b) i‖ := by
    apply proj_eq (unitDir_norm _)
    simpa only [Fin.cast_val_eq_self] using h.dir i.val
  apply le_of_mul_le_mul_left _ (by norm_num : (0 : ℝ) < 2)
  rw [← paired_identity z U b l hp, Finset.mul_sum]
  refine sum_le_sum fun i _ => ?_
  have h₁ : ‖U i + U (i + (l : Fin n))‖ = 2 * cos (turn B l i) :=
    h.norm_sum hl (by omega) i
  have h₂ : ‖U (i + (l : Fin n)) + U (i + ((l + b : ℕ) : Fin n))‖ =
      2 * cos (turn B b (i + (l : Fin n))) := by
    rw [Nat.cast_add, ← add_assoc]
    exact h.norm_sum hb (by omega) _
  refine (add_le_add (proj_le _ _) (proj_le _ _)).trans ?_
  rw [h₁, h₂]
  exact le_of_eq (by ring)

end Erdos1045.Perimeter
