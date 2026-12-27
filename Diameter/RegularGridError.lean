module

public import Diameter.Defs
public import Diameter.RegularGrid
public import Diameter.FourierLayer
public import Diameter.FourierSpectrum
import Diameter.BuildAfterWordJointCheck

/-!
# Propagating the chord grid through a quotient

Every denominator sine used by the finite spectral computation is at
least 1/100. Working at scale 10^40 leaves room for the loss from both
reciprocal factors, the integer weights and the two guard digits.
-/

@[expose] public section

noncomputable section

namespace Erdos1045.RegularGrid

open Spectral Perimeter Real

def Close (x y : ℝ) : Prop := |x| ≤ 1 ∧ |x-y| ≤ 1/10^39

variable {a b c d x y z t f : ℝ}

theorem Close.neg (ha : Close a x) : Close (-a) (-x) := by
  rw [Close, abs_neg, show -a - -x = -(a-x) by ring, abs_neg]
  exact ha

theorem Close.product (ha : Close a x) (hb : Close b y) :
    |a*b - x*y| ≤ 3/10^39 := by
  have hx : |x| ≤ 2 := by
    have hh : |x| ≤ |x-a|+|a| := by simpa using abs_add_le (x-a) a
    rw [abs_sub_comm x a] at hh
    linarith only [hh,ha.1,ha.2]
  rw [show a*b-x*y = (a-x)*b + x*(b-y) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_mul]
  have h₁ := mul_le_mul ha.2 hb.1 (abs_nonneg _) (by norm_num)
  have h₂ := mul_le_mul hx hb.2 (abs_nonneg _) (by norm_num)
  linarith only [h₁,h₂]

theorem Close.lower (hc : Close c z) (hc' : 1/100 ≤ c) : 1/200 ≤ z := by
  linarith only [hc', (abs_le.mp hc.2).2]

theorem guarded_error (ha : Close a x) (hb : Close b y)
    (hc : Close c z) (hd : Close d t) (hc' : 1/100 ≤ c) (hd' : 1/100 ≤ d)
    (hf : |f| ≤ 126) :
    |100 * (D : ℝ) * (f * (a*b) / (c*d)) - 100 * D * (f * (x*y) / (z*t))| ≤ 1 := by
  have hp : 1/10000 ≤ c*d :=
    (show (1 : ℝ) / 10000 = 1/100 * (1/100) by norm_num).trans_le
      (mul_le_mul hc' hd' (by norm_num) (by linarith))
  have hq : 1/40000 ≤ z*t :=
    (show (1 : ℝ) / 40000 = 1/200 * (1/200) by norm_num).trans_le
      (mul_le_mul (hc.lower hc') (hd.lower hd') (by norm_num)
        ((show (0 : ℝ) ≤ 1/200 by norm_num).trans (hc.lower hc')))
  have hp' : 0 < c*d := by linarith
  have hq' : 0 < z*t := by linarith
  have hab : |a*b| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul ha.1 hb.1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hcd : |c*d| ≤ 1 := by
    rw [abs_mul]
    exact (mul_le_mul hc.1 hd.1 (abs_nonneg _) zero_le_one).trans (by norm_num)
  have hnum : |a*b*(z*t)-x*y*(c*d)| ≤ 6/10^39 := by
    rw [show a*b*(z*t)-x*y*(c*d) =
      (a*b-x*y)*(c*d) - (c*d-z*t)*(a*b) by ring]
    refine (abs_sub _ _).trans ?_
    rw [abs_mul (a*b-x*y), abs_mul (c*d-z*t)]
    linarith only [mul_le_mul (ha.product hb) hcd (abs_nonneg _) (by norm_num),
      mul_le_mul (hc.product hd) hab (abs_nonneg _) (by norm_num)]
  rw [← mul_sub, div_sub_div _ _ hp'.ne' hq'.ne',
    show f*(a*b)*(z*t) - c*d*(f*(x*y)) = f * (a*b*(z*t)-x*y*(c*d)) by ring,
    abs_mul, abs_div, abs_mul f, abs_of_pos (mul_pos (by norm_num : (0:ℝ)<100) D_pos),
    abs_of_pos (mul_pos hp' hq'), ← mul_div_assoc,
    div_le_iff₀ (mul_pos hp' hq'), one_mul]
  have hnum' := mul_le_mul hf hnum (abs_nonneg _) (by norm_num)
  have hden := mul_le_mul hp hq (by norm_num) hp'.le
  exact (mul_le_mul_of_nonneg_left hnum' (mul_pos (by norm_num) D_pos).le).trans
    ((show (100 : ℝ) * D * (126 * (6 / 10^39)) ≤
      1/10000 * (1/40000) by norm_num [D]).trans hden)

theorem floor_error (a b : ℤ) (hb : 0 < b) :
    |(a : ℝ) / b - ((a / b : ℤ) : ℝ)| ≤ 1 := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb
  have h₁ : ((a/b : ℤ) : ℝ) ≤ (a : ℝ) / b := by
    rw [le_div_iff₀ hb']
    exact_mod_cast Int.ediv_mul_le a hb.ne'
  have h₂ : (a : ℝ) / b < ((a/b : ℤ) : ℝ) + 1 := by
    rw [div_lt_iff₀ hb']
    exact_mod_cast (Int.ediv_lt_iff_lt_mul hb).mp (show a/b < a/b+1 by omega)
  rw [abs_le]
  constructor <;> linarith

theorem to_floor {x : ℝ} {a b : ℤ} (hb : 0 < b) (h : |x - (a : ℝ) / b| ≤ 1) :
    |x - ((a / b : ℤ) : ℝ)| ≤ 2 := by
  exact (abs_sub_le _ _ _).trans ((add_le_add h (floor_error a b hb)).trans (by norm_num))

theorem rounded {x : ℝ} {m : ℤ} (a : ℤ) (hm : 4 ≤ m)
    (h : |(2 * (m : ℝ)) * x - (a : ℝ)| ≤ 4) :
    |x - (((a + m)/(2*m) : ℤ) : ℝ)| ≤ 1 := by
  have hp : 0 < 2*m := by omega
  have hlo := Int.ediv_mul_le (a+m) hp.ne'
  have hhi := (Int.ediv_lt_iff_lt_mul hp).mp (show (a+m)/(2*m) < (a+m)/(2*m)+1 by omega)
  have hlo' := (Int.cast_le (R := ℝ)).mpr hlo
  have hhi' := (Int.cast_lt (R := ℝ)).mpr hhi
  push_cast at hlo' hhi'
  have hm' : (4:ℝ) ≤ m := by exact_mod_cast hm
  have hx : 0 < (2:ℝ)*m := by linarith
  rw [abs_le] at h ⊢
  constructor
  · apply le_of_mul_le_mul_left _ hx
    linarith only [h.1,hlo',hm']
  · apply le_of_mul_le_mul_left _ hx
    linarith only [h.2,hhi',hm']

end Erdos1045.RegularGrid
