module

public import Diameter.FourierPrices
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Data.Nat.Sqrt
import Diameter.BuildGroup0208

/-!
# Integer enclosures of diameter and entropy radius caps
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

open Cone Perimeter Real

def root (k u : ℕ) : Ticks :=
  let z := Nat.sqrt (2*k*u*10^28)
  ⟨z,z+1⟩

def length (k u : ℕ) : Ticks :=
  (Ticks.exactNat (k*out + u*10^12)).add (root k u)

def diameter (n k : ℕ) := (Ticks.exactNat (out*den)).quot (s n k)

def radiusTicks (n k u : ℕ) : Ticks :=
  if u = 0 then diameter n k
  else (diameter n k).cap (((length k u).mul (s n 1)).quot (s n k))

def radius (n k u : ℕ) : Fixed :=
  let p := radiusTicks n k u
  ⟨p.lo,p.hi⟩

theorem root_holds (k u : ℕ) :
    (root k u).Holds (√(2 * (k:ℝ) * (u/10000)) * out) := by
  let z := 2*k*u*10^28
  have he : (√(2 * (k:ℝ) * (u/10000)) * out)^2 = (z:ℝ) := by
    rw [mul_pow, sq_sqrt (by positivity)]
    unfold z out
    push_cast
    ring
  constructor
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    exact_mod_cast Nat.sqrt_le' z
  · apply le_of_sq_le_sq _ (by positivity)
    rw [he]
    exact_mod_cast (Nat.lt_succ_sqrt' z).le

theorem length_holds (k u : ℕ) :
    (length k u).Holds (((k:ℝ) + u/10000 + √(2 * (k:ℝ) * (u/10000))) * out) := by
  unfold length
  convert (Ticks.exactNat_holds (k*out + u*10^12)).add (root_holds k u) using 1
  unfold out
  push_cast
  ring

variable {n k : ℕ}

theorem diameter_holds (hg : GridValid n) (hk : k ∈ layers n) :
    (diameter n k).Holds (1 / sin (angle n k) * out) := by
  have h := (Ticks.exactNat_holds (out*den)).quot (hg.s_holds _ (mem_layers.mp hk).2)
    (hg.s_pos _ hk)
  rw [Nat.cast_mul, mul_div_mul_right _ _ (by norm_num [den, RegularGrid.D] : (den:ℝ) ≠ 0)] at h
  rw [div_mul_eq_mul_div, one_mul]
  exact h

theorem radius_holds (hg : GridValid n) (hk : k ∈ layers n) (u : ℕ) :
    (radius n k u).interval.Holds (Dual.capRadius n k u) := by
  have hd : (den : ℝ) ≠ 0 := by norm_num [den, RegularGrid.D]
  have ho : 0 < out := by decide
  have hh := mem_layers.mp hk
  have hp : (radiusTicks n k u).Holds (Dual.capRadius n k u * out) := by
    simp only [radiusTicks, Dual.capRadius]
    split
    · exact diameter_holds hg hk
    rw [min_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ out)]
    apply (diameter_holds hg hk).cap
    have hv := ((length_holds k u).mul (hg.s_holds 1 (by omega))).quot
      (hg.s_holds k hh.2) (hg.s_pos k hk)
    convert hv using 1
    rw [← mul_assoc, mul_div_mul_right _ _ hd]
    ring
  have he := hp.box ho
  rw [mul_div_cancel_right₀ _ (by positivity : (out : ℝ) ≠ 0)] at he
  simpa only [Fixed.interval, radius, Rat.cast_intCast, Int.cast_natCast, Ticks.box] using he

end Erdos1045.Spectral.Prices
