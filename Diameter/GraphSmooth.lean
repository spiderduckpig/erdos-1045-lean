module

public import Diameter.GraphSmoothDist
public import Diameter.GraphSpans
public import Diameter.GraphCosLaw
public import Diameter.SmallForm

/-!
# Global upper quadratic for an arbitrary closed chord

A positive product of coefficients calls for an upper cosine secant.
A negative product uses the lower endpoint. The alternative derivative
bound remains valid without a proximity assumption on the endpoint.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Sine

open Finset Real Form

variable {ι κ : Type*}

namespace Smooth

def factor (c : List ℕ) (j l : ℕ) (p a : ℝ) (near : Bool) : ℝ :=
  if 0 ≤ p then curve true a ((hi c j l : ℝ)*π/3) near
  else curve false a ((lo c j l : ℝ)*π/3) near

def term (c : List ℕ) (j l : ℕ) (p a : ℝ) (v : ι → ℝ) (near : Bool) : Form ι κ :=
  scale p (scale (-sin a) (lin v) + scale (factor c j l p a near) (sq v))

def cost (n : ℕ) (c : List ℕ) (e t : ℕ → ℝ)
    (v : ℕ → ℕ → ι → ℝ) (near : ℕ → ℕ → Bool) : Form ι κ :=
  let D := dist n e t
  const (log D / 2) + total (range n) fun l => total (range l) fun j =>
    term c j l (e j * e l / D) (t l - t j) (v j l) (near j l)

theorem dist_change (n : ℕ) (e t u : ℕ → ℝ) :
    dist n e u - dist n e t =
      2 * ∑ l ∈ range n, ∑ j ∈ range l,
        e j * e l * (cos (u l - u j) - cos (t l - t j)) := by
  simp only [dist,mul_sub,sum_sub_distrib]
  ring

theorem tangent {a D v : ℝ} (ha : 0 < a) (hD : 0 < D) (h : a^2 - D = 2*v) :
    log a ≤ log D / 2 + v/D := by
  have hl := log_le_sub_one_of_pos (div_pos (sq_pos_of_pos ha) hD)
  rw [log_div (sq_pos_of_pos ha).ne' hD.ne',log_pow,Nat.cast_ofNat] at hl
  have hs : a^2 / D - 1 = 2 * (v/D) := by
    rw [← mul_div_assoc,← h,sub_div,div_self hD.ne']
  linarith

variable [Fintype ι] [Fintype κ]

theorem val_term (c : List ℕ) (j l : ℕ) (p a z : ℝ) (v x : ι → ℝ) (u : κ → ℝ)
    (near : Bool) (ha : a ∈ Set.Icc 0 π) (hz : z ∈ Set.Icc 0 π)
    (hl : (lo c j l : ℝ)*π/3 ≤ z) (hh : z ≤ (hi c j l : ℝ)*π/3)
    (hv : dot v x = z - a) :
    p * (cos z - cos a) ≤ val x u (term c j l p a v near) := by
  simp only [term,val_scale,val_add,val_lin,val_sq,hv,factor]
  split
  next hp => exact mul_le_mul_of_nonneg_left (cos_upper ha hz (hi_mem c j l) hh near) hp
  next hp =>
    exact mul_le_mul_of_nonpos_left (cos_lower ha hz (lo_mem c j l) hl near)
      (le_of_not_ge hp)

end Smooth

namespace Chart

variable [Fintype ι] [Fintype κ] {n : ℕ} [NeZero n] {z : Fin n → ℂ}
  (d : Chart z) {c : List ℕ}

theorem smooth_bound (hc : List.ofFn d.c = c) (i j : Fin n) (r : ℝ)
    (t : ℕ → ℝ) (v : ℕ → ℕ → ι → ℝ) (near : ℕ → ℕ → Bool)
    (x : ι → ℝ) (u : κ → ℝ)
    (hd : 0 < ‖d.slotsFn i - d.slotsFn j‖)
    (hD : 0 < Smooth.dist n (Smooth.E c i.val j.val r) t)
    (ha : ∀ j l, j < l → l < n → t l - t j ∈ Set.Icc 0 π)
    (hv : ∀ j l, j < l → l < n → dot (v j l) x = d.t l - d.t j - (t l - t j)) :
    log ‖d.slotsFn i - d.slotsFn j‖ ≤
      val x u (Smooth.cost n c (Smooth.E c i.val j.val r) t v near) := by
  have he := Smooth.dist_change n (Smooth.E c i.val j.val r) t d.t
  rw [d.smooth_dist hc] at he
  apply (Smooth.tangent hd hD he).trans
  simp only [Smooth.cost,val_add,val_const,val_total,sum_div]
  refine add_le_add le_rfl (sum_le_sum fun l hl => sum_le_sum fun k hk => ?_)
  have hl' := mem_range.mp hl
  have hk' := mem_range.mp hk
  rw [← div_mul_eq_mul_div]
  exact Smooth.val_term _ _ _ _ _ _ _ _ _ _ (ha _ _ hk' hl') (d.span_mem hk'.le hl'.le)
    (d.span_lo hc hk'.le hl'.le) (d.span_hi hc hk'.le hl'.le) (hv _ _ hk' hl')

end Chart

end Erdos1045.Sine
