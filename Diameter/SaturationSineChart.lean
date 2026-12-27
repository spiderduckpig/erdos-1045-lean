module

public import Diameter.SaturationBlocks
public import Diameter.GraphConvex
public import Mathlib.Algebra.BigOperators.Intervals

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset
open scoped Real
open Fin.NatCast

variable {n : ℕ} [NeZero n] {z : Fin n → ℂ}

/-- The sites are indexed in gap order by σ. The real angles lift the
directions of the contacts, and the P's are the successive cycle vertices
in the same translated, rotated and rescaled coordinates. -/
structure Chart (z : Fin n → ℂ) extends Blocks n where
  σ : Equiv.Perm (Fin n)
  origin : ℂ
  scale : ℂ
  scale_norm : ‖scale‖ = 2
  feasible : Feasible z
  t : ℕ → ℝ
  t_zero : t 0 = 0
  t_period : ∀ k, t (k+n) = t k + π
  t_step : ∀ k, k < n → t k < t (k+1)
  P : ℕ → ℂ
  P_zero : P 0 = 0
  P_end : P h = P 0
  P_step : ∀ j, j < h → P (j+1) = P j + (-1 : ℂ)^j * Complex.exp ((t (J j) : ℂ) * Complex.I)
  slots : ∀ j k, j < h → J j ≤ k → k < J (j+1) →
    (z (σ (k : Fin n)) - origin) / scale =
    P (j+1) - (-1 : ℂ)^j * Complex.exp ((t k : ℂ) * Complex.I)
  block_end : ∀ j, j < h → P ((j+2) % h) =
    P (j+1) - (-1 : ℂ)^j * Complex.exp ((t (J (j+1)) : ℂ) * Complex.I)
  ccw : Equiv.Perm (Fin n)
  boundary : BoundaryOrder (z ∘ ccw)
  next : ∀ j k, j < h → J j ≤ k → k < J (j+1) →
    ccw.symm (σ (k : Fin n)) + 1 =
      ccw.symm (σ (if k+1 < J (j+1) then ((k+1 : ℕ) : Fin n) else (J ((j+2) % h) : Fin n)))
  is_core : ∀ k : ℕ, k < n →
    (σ (k : Fin n) ∈ Thrackle.core (diameterGraph z) ↔ ∃ j, j < h ∧ J j = k)

namespace Chart

variable (d : Chart z)

def q (k : ℕ) : ℝ := d.t (k+1) - d.t k

def u (k : ℕ) : ℂ := Complex.exp ((d.t k : ℂ) * Complex.I)

def site (k : ℕ) : ℂ := (z (d.σ (k : Fin n)) - d.origin) / d.scale

theorem q_pos (k : ℕ) (hk : k < n) : 0 < d.q k := sub_pos.mpr (d.t_step k hk)

theorem t_eq_sum (k : ℕ) : d.t k = ∑ i ∈ range k, d.q i := by
  unfold q
  rw [sum_range_sub,d.t_zero,sub_zero]

theorem t_end : d.t n = π := by simpa only [d.t_zero,zero_add] using d.t_period 0

theorem sum_q : (∑ i ∈ range n, d.q i) = π := (d.t_eq_sum n).symm.trans d.t_end

theorem q_period (k : ℕ) : d.q (k+n) = d.q k := by
  rw [q,show k+n+1 = k+1+n by omega,d.t_period,d.t_period,add_sub_add_right_eq_sub,q]

theorem u_zero : d.u 0 = 1 := by simp [u,d.t_zero]

theorem u_neg (k : ℕ) : d.u (k+n) = -d.u k := by
  simp only [u,d.t_period,Complex.ofReal_add,add_mul,Complex.exp_add,Complex.exp_pi_mul_I]
  ring

theorem norm_u (k : ℕ) : ‖d.u k‖ = 1 := by simp [u]

theorem site_eq (j k : ℕ) (hj : j < d.h) (hlo : d.J j ≤ k) (hhi : k < d.J (j+1)) :
    d.site k = d.P (j+1) - (-1 : ℂ)^j * d.u k := d.slots j k hj hlo hhi

theorem site_start (j : ℕ) (hj : j < d.h) : d.site (d.J j) = d.P j := by
  rw [d.site_eq j _ hj le_rfl (d.J_step _ hj),d.P_step j hj,u,add_sub_cancel_right]

theorem cycle_step (j : ℕ) (hj : j < d.h) :
    d.P (j+1) - d.P j = (-1 : ℂ)^j * d.u (d.J j) := by
  rw [d.P_step j hj,add_sub_cancel_left,u]

theorem closure : (∑ j ∈ range d.h, (-1 : ℂ)^j * d.u (d.J j)) = 0 := by
  rw [sum_congr rfl (fun j hj => (d.cycle_step j (mem_range.mp hj)).symm),
    sum_range_sub,d.P_end,sub_self]

theorem P_eq_sum (k : ℕ) (hk : k ≤ d.h) :
    d.P k = ∑ j ∈ range k, (-1 : ℂ)^j * d.u (d.J j) := by
  rw [sum_congr rfl (fun j hj => (d.cycle_step j ((mem_range.mp hj).trans_le hk)).symm),
    sum_range_sub,d.P_zero,sub_zero]

theorem dist_eq (k l : ℕ) :
    ‖d.site k - d.site l‖ = ‖z (d.σ (k : Fin n)) - z (d.σ (l : Fin n))‖ / 2 := by
  rw [site,site,← sub_div,sub_sub_sub_cancel_right,norm_div,d.scale_norm]

theorem dist_le_one (k l : ℕ) : ‖d.site k - d.site l‖ ≤ 1 := by
  rw [d.dist_eq,div_le_one (by norm_num : (0 : ℝ) < 2)]
  exact d.feasible _ _

end Chart

end Erdos1045.Sine
