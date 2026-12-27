module

public import Diameter.Defs
public import Diameter.IntervalPairDefs

@[expose] public section

namespace Erdos1045.SecantMatrix.LogPair

open Secant.Price

theorem nearest_le {a b : ℤ} (hb : 0 < b) :
    |(a : ℝ) / b - (nearest a b : ℝ)| ≤ 1/2 := by
  have hp : 0 < 2 * b := by omega
  have hlo : ((nearest a b : ℝ)) * (2 * (b : ℝ)) ≤ 2 * (a : ℝ) + b := by
    exact_mod_cast Int.ediv_mul_le (2*a+b) hp.ne'
  have hhi : 2 * (a : ℝ) + b < ((nearest a b : ℝ) + 1) * (2 * (b : ℝ)) := by
    exact_mod_cast Int.lt_ediv_add_one_mul_self (2*a+b) hp
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  rw [abs_le, le_sub_iff_add_le, sub_le_iff_le_add, le_div_iff₀ hb', div_le_iff₀ hb']
  constructor <;> linarith only [hlo, hhi]

theorem round_near {a b : ℤ} {x y : ℝ} (hb : 0 < b)
    (h : 10000000000000 * y = (a : ℝ) / b)
    (e : |x-y| ≤ 1/20000000000000) : Near (nearest a b) x := by
  unfold Near
  rw [show (10000000000000 : ℝ)*x - nearest a b = 10000000000000*(x-y) +
    ((a : ℝ)/b - nearest a b) by rw [← h]; ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul, abs_of_pos (by norm_num : (0:ℝ) < 10000000000000)]
  linarith only [e, nearest_le (a := a) hb]

noncomputable def center (d : Tick) : ℂ :=
  ⟨(d.x : ℝ)/10000000000000000000, (d.y : ℝ)/10000000000000000000⟩

variable {d : Tick} {l k : ℤ} {z : ℂ}

theorem center_bound (hz : d.Near (10000000000000000000 * z) 2) :
    ‖center d - z‖ ≤ 3/10000000000000000000 := by
  have hx := abs_le.mp hz.1
  have hy := abs_le.mp hz.2
  rw [show (10000000000000000000 : ℂ) = ((10000000000000000000 : ℝ) : ℂ) by norm_num] at hx hy
  simp only [Complex.mul_re, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
    sub_zero, add_zero] at hx hy
  have hs : |(center d - z).re| ≤ 2/10000000000000000000 := by
    rw [Complex.sub_re, abs_le]
    simp only [center]
    constructor <;> linarith only [hx.1, hx.2]
  have ht : |(center d - z).im| ≤ 2/10000000000000000000 := by
    rw [Complex.sub_im, abs_le]
    simp only [center]
    constructor <;> linarith only [hy.1, hy.2]
  have hs' := sq_le_sq' (abs_le.mp hs).1 (abs_le.mp hs).2
  have ht' := sq_le_sq' (abs_le.mp ht).1 (abs_le.mp ht).2
  have hn := Complex.sq_norm (center d - z)
  rw [Complex.normSq_apply, ← sq, ← sq] at hn
  nlinarith only [hs', ht', hn]

end Erdos1045.SecantMatrix.LogPair
