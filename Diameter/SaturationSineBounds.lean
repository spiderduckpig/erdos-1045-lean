module

public import Diameter.SaturationSineChart

@[expose] public section

noncomputable section

namespace Erdos1045.Sine.Chart

open Finset Fin.NatCast
open scoped Real

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ} (d : Chart z)

theorem t_strict {i j : ℕ} (hij : i < j) (hj : j ≤ n) : d.t i < d.t j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rcases (Nat.le_of_lt_succ hij).eq_or_lt with h|h
    · exact h ▸ d.t_step j hj
    · exact (ih h (by omega)).trans (d.t_step j hj)

theorem t_mono {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : d.t i ≤ d.t j :=
  hij.eq_or_lt.elim (fun h => by rw [h]) (fun h => (d.t_strict h hj).le)

theorem t_bounds {k : ℕ} (hk : k ≤ n) : 0 ≤ d.t k ∧ d.t k ≤ π := by
  exact ⟨d.t_zero ▸ d.t_mono (Nat.zero_le k) hk, d.t_end ▸ d.t_mono hk le_rfl⟩

theorem sum_interval {a b : ℕ} (hab : a ≤ b) :
    (∑ k ∈ Ico a b, d.q k) = d.t b - d.t a := sum_Ico_sub d.t hab

theorem norm_u_sub (a b : ℕ) (hab : a ≤ b) (hb : b ≤ n) :
    ‖d.u b - d.u a‖ = 2 * Real.sin ((d.t b - d.t a) / 2) := by
  have he : d.u b - d.u a =
      (Complex.exp (Complex.I * ((d.t b - d.t a : ℝ) : ℂ)) - 1) * d.u a := by
    rw [sub_mul,one_mul,u,u,← Complex.exp_add,Complex.ofReal_sub]
    congr 2
    ring
  have h₁ := d.t_mono hab hb
  have h₂ := (d.t_bounds (hab.trans hb)).1
  have h₃ := (d.t_bounds hb).2
  have hs := Real.sin_nonneg_of_nonneg_of_le_pi
    (show 0 ≤ (d.t b - d.t a)/2 by linarith) (by linarith [Real.pi_pos])
  rw [he,norm_mul,d.norm_u,mul_one,Complex.norm_exp_I_mul_ofReal_sub_one,
    Real.norm_of_nonneg (mul_nonneg zero_le_two hs)]

/-- The two extreme partners of a block lie at distance at most one. -/
theorem block_chord (j : ℕ) (hj : j < d.h) :
    ‖d.u (d.J (j+1)) - d.u (d.J j)‖ ≤ 1 := by
  have hm := Nat.mod_lt (j+2) (show 0 < d.h by have := d.h_min; omega)
  have hh := d.dist_le_one (d.J j) (d.J ((j+2) % d.h))
  rw [d.site_start _ hj,d.site_start _ hm,d.block_end j hj,d.P_step j hj] at hh
  calc
    _ = ‖(-1 : ℂ)^j * (d.u (d.J (j+1)) - d.u (d.J j))‖ := by simp
    _ = ‖d.P j - (d.P j + (-1 : ℂ)^j * d.u (d.J j) - (-1 : ℂ)^j * d.u (d.J (j+1)))‖ := by
      congr 1
      ring
    _ ≤ 1 := hh

theorem block_angle_le (j : ℕ) (hj : j < d.h) :
    d.t (d.J (j+1)) - d.t (d.J j) ≤ π / 3 := by
  have h := d.block_chord j hj
  rw [d.norm_u_sub _ _ (d.J_step j hj).le (d.J_le_n hj)] at h
  have h₁ := (d.t_bounds (d.J_lt_n hj).le).1
  have h₂ := (d.t_bounds (d.J_le_n hj)).2
  by_contra! he
  have ht := Real.sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2) ≤ π/6 by linarith [Real.pi_pos])
    (show (d.t (d.J (j+1)) - d.t (d.J j))/2 ≤ π/2 by linarith) (by linarith)
  rw [Real.sin_pi_div_six] at ht
  linarith

theorem block_sum_le (j : ℕ) (hj : j < d.h) :
    (∑ k ∈ Ico (d.J j) (d.J (j+1)), d.q k) ≤ π / 3 := by
  rw [d.sum_interval (d.J_step j hj).le]
  exact d.block_angle_le j hj

theorem block_sum_three (hh : d.h = 3) (j : ℕ) (hj : j < d.h) :
    (∑ k ∈ Ico (d.J j) (d.J (j+1)), d.q k) = π / 3 := by
  rw [d.sum_interval (d.J_step j hj).le]
  have ha := d.block_angle_le 0 (by omega)
  have hb := d.block_angle_le 1 (by omega)
  have hc := d.block_angle_le 2 (by omega)
  rw [d.J_zero,d.t_zero] at ha
  rw [show 2+1 = d.h by omega,d.J_end,d.t_end] at hc
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with h|h|h
  · rw [h,d.J_zero,d.t_zero]
    linarith
  · rw [h]
    linarith
  · rw [h,show 2+1 = d.h by omega,d.J_end,d.t_end]
    linarith

end Erdos1045.Sine.Chart
