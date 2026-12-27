module

public import Diameter.Defs
public import Diameter.RegularPriceData
public import Diameter.IntervalPi
public import Mathlib.Tactic.IntervalCases

/-!
# Rational tests for the short chord prices

Check the upper endpoint of each cell. An upper bound for the
exponential gives the required logarithmic lower bound.
-/

@[expose] public section

namespace Erdos1045.Perimeter.ShortPrice

open QI (point holds_point)

def piBox : QI := ⟨3141592653589 / 10^12, 3141592653590 / 10^12⟩

def arc (k : ℕ) := piBox.scale (k / (4096 : ℚ))

def p (k : ℕ) : ℚ := priceNum k / 10^12

def s (k : ℕ) := (arc k).sin 14

def c (k : ℕ) := (arc k).cos 14

def t (k : ℕ) := (piBox.scale (1/2) - arc k).hi / p k

def depth (k : ℕ) : ℕ :=
  if k < 16 then 40 else if k < 64 then 30 else if k < 256 then 24
  else if k < 512 then 20 else 16

def test (k : ℕ) : Bool :=
  decide (0 < p k ∧ (s k).hi ≤ ((c k).scale (p k)).lo ∧
    (point (t k)).ExpOK (depth k) ∧
    (((s k).scale (p k)) * ((point (t k)).exp (depth k))).hi ≤
      ((s k).scale (p k) + c k).lo)

def rangeCheck (first count : ℕ) :=
  QI.allN (fun j => test (first + j)) count

set_option maxRecDepth 12000
set_option maxHeartbeats 5000000

private theorem chunk0 : rangeCheck 1 64 = true := by decide +kernel
private theorem chunk1 : rangeCheck 65 64 = true := by decide +kernel
private theorem chunk2 : rangeCheck 129 64 = true := by decide +kernel
private theorem chunk3 : rangeCheck 193 64 = true := by decide +kernel
private theorem chunk4 : rangeCheck 257 64 = true := by decide +kernel
private theorem chunk5 : rangeCheck 321 64 = true := by decide +kernel
private theorem chunk6 : rangeCheck 385 64 = true := by decide +kernel
private theorem chunk7 : rangeCheck 449 64 = true := by decide +kernel
private theorem chunk8 : rangeCheck 513 64 = true := by decide +kernel
private theorem chunk9 : rangeCheck 577 64 = true := by decide +kernel
private theorem chunk10 : rangeCheck 641 64 = true := by decide +kernel
private theorem chunk11 : rangeCheck 705 64 = true := by decide +kernel
private theorem chunk12 : rangeCheck 769 64 = true := by decide +kernel
private theorem chunk13 : rangeCheck 833 64 = true := by decide +kernel
private theorem chunk14 : rangeCheck 897 64 = true := by decide +kernel
private theorem chunk15 : rangeCheck 961 64 = true := by decide +kernel

theorem test_all {k : ℕ} (hk : 1 ≤ k) (hk' : k ≤ 1024) : test k = true := by
  have h (i : ℕ) (hi : i < 16) : rangeCheck (1 + 64 * i) 64 = true := by
    interval_cases i
    · exact chunk0
    · exact chunk1
    · exact chunk2
    · exact chunk3
    · exact chunk4
    · exact chunk5
    · exact chunk6
    · exact chunk7
    · exact chunk8
    · exact chunk9
    · exact chunk10
    · exact chunk11
    · exact chunk12
    · exact chunk13
    · exact chunk14
    · exact chunk15
  have hb := QI.allN_iff.mp (h ((k-1)/64) (by omega)) ((k-1)%64) (by omega)
  rwa [show 1 + 64 * ((k-1)/64) + (k-1)%64 = k by omega] at hb

end Erdos1045.Perimeter.ShortPrice
