module

public import Diameter.Defs
public import Diameter.TailFilterCore

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Tail

variable {m n : ℕ} [NeZero n] {K G ξ D W : ℝ} {U X u : ZMod n → ℂ}

theorem Split.forced_rate (h : Split U X u m) (hn : 6 ≤ n) (hm : n = 2*m)
    (coeff : ∀ i < n, Box.gamma n i ≤ G)
    (hk : 1 ≤ K) (hk' : (n : ℝ) ≤ (K-1)*(2*((n : ℝ)-4))) (hmass : K*G ≤ 1)
    (hr : ξ^2 = mean (fun i => (radial U i)^2)) :
    energy X ≤ ξ^2 / 2 := by
  have hK : 0 ≤ K := zero_le_one.trans hk
  have hx := h.mass hm hn hK (fun _ hl hu => b_pair_upper hl hu hk hk')
  have hV := mul_le_mul_of_nonneg_left
    (V_first_bound coeff hn ⟨m, by omega⟩ (radial U)) hK
  have hc := mul_le_mul_of_nonneg_right hmass
    (sub_nonneg.mpr (first_lower (by omega : 3 ≤ n) (radial U)))
  linarith only [hx, hV, hc, hr]

theorem Split.total_rate (h : Split U X u m) (hn : 6 ≤ n) (hm : n = 2*m)
    (coeff : ∀ i < n, Box.gamma n i ≤ G)
    (hk : 1 ≤ K) (hk' : (n : ℝ) ≤ (K-1)*(2*((n : ℝ)-4))) (hmass : K*G ≤ 1)
    (hD : 0 ≤ D) (hD' : K ≤ D^2)
    (hr : 0 ≤ ξ) (hr' : ξ^2 = mean (fun i => (radial U i)^2))
    (hw : 0 ≤ W) (hw' : W^2 = V (edgeReal U)) :
    energy U ≤ (D*W + 0.708*ξ)^2 := by
  have hv := h.free_mass hm hn (zero_le_one.trans hk) (fun _ hl hu => b_pair_upper hl hu hk hk')
  rw [← h.V_total, ← hw'] at hv
  have hx := h.forced_rate hn hm coeff hk hk' hmass hr'
  have he : U = u + X := by
    funext i
    rw [h.total, Pi.add_apply, add_comm]
  rw [he, ← sizeSq_ratios, ratios_add]
  refine size_triangle (by positivity) (by positivity) ?_ ?_
  · rw [sizeSq_ratios, mul_pow]
    exact hv.trans (mul_le_mul_of_nonneg_right hD' (sq_nonneg _))
  · rw [sizeSq_ratios, mul_pow]
    linarith only [hx, sq_nonneg ξ]

end Erdos1045.Tail
