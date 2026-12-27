module

public import Diameter.ConvexLowData
public import Diameter.IntervalFast
import Diameter.BuildAfterIntervalPotentialProofB

/-!
# Exact prices of the short chains

There are no spectral box terms. The only transcendental quantity left in
the price is the secant of the half-step in the perimeter estimate.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

open Finset Real Perimeter

def multiplierSum (f : ℕ → ℤ) : ℕ → ℤ
  | 0 => 0
  | k+1 => multiplierSum f k + f (k+1)

theorem multiplierSum_eq (f : ℕ → ℤ) (m : ℕ) :
    (multiplierSum f m : ℝ) = ∑ k ∈ Icc 1 m, (f k : ℝ) := by
  induction m with
  | zero => simp [multiplierSum]
  | succ m ih =>
    rw [multiplierSum, Int.cast_add, ih, sum_Icc_succ_top (by omega)]

def qD (w : DualInput) (n : ℕ) (D : ℚ) (b : Bool) : ℚ :=
  -((w.edge : ℚ)/10^13) + ((w.log : ℚ)/10^13) * ((n:ℚ)-1) / n -
  ((w.mean : ℚ)/10^13) * D / (n:ℚ)^2 - ((w.far : ℚ)/10^13) -
  (162/100) * ((w.proj : ℚ)/10^13) -
  ((multiplierSum (fun k => w.radial k) (n/2) : ℚ)/10^13) * (2 * D / (n:ℚ)^2) -
  (if b then 0 else 2)

def qZ (w : DualInput) (n : ℕ) : ℚ :=
  ((w.mean : ℚ)/10^13) + (81/100) * ((w.proj : ℚ)/10^13) -
  ((multiplierSum w.xiX (n/2) : ℚ)/10^13)


theorem qD_eq (w : DualInput) (n : ℕ) (D : ℚ) (b : Bool) (hw : w.boxes = []) :
    (qD w n D b : ℝ) = w.real.d n D 0 b := by
  rw [qD, Rat.cast_sub]
  have hb : (((if b then 0 else 2) : ℚ) : ℝ) = if b then 0 else 2 := by
    cases b <;> norm_num
  rw [hb]
  simp only [Dual.d, DualInput.real, hw, List.map_nil, List.sum_nil, sub_zero, Rat.cast_sub, Rat.cast_add, Rat.cast_div, Rat.cast_neg,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_one, Rat.cast_pow, Rat.cast_intCast,
    multiplierSum_eq, Int.cast_natCast, layers, ← sum_div,
    show (1.62 : ℝ) = 162/100 by norm_num]

theorem qZ_eq (w : DualInput) (n : ℕ) : (qZ w n : ℝ) = w.real.zeta n := by
  simp only [qZ, Dual.zeta, DualInput.real, Rat.cast_sub, Rat.cast_add, Rat.cast_div,
    Rat.cast_natCast, Rat.cast_ofNat, Rat.cast_mul, Rat.cast_pow, Rat.cast_intCast,
    multiplierSum_eq, layers, ← sum_div, show (0.81 : ℝ) = 81/100 by norm_num]

def halfCos (n : ℕ) : QI := ((GridAngle.stepBox n).scale (1/2)).cos 16

def secCap (n : ℕ) : ℚ := (((halfCos n)⁻¹).round (10^18)).hi

theorem sec_le (n : ℕ) (h : (halfCos n).Away) :
    (cos (π / (2*n)))⁻¹ ≤ (secCap n : ℝ) := by
  have hc := ((GridAngle.step_holds n).scale (1/2)).cos 16
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat,
    show (1 : ℝ) / 2 * (π / n) = π / (2*n) by ring] at hc
  exact ((hc.inv h).round (10^18) (by decide)).2


def qTotal (w : DualInput) (n : ℕ) : ℚ :=
  ((w.edge : ℚ)/10^13) * (n:ℚ)^2 * (secCap n - 1) / 2 -
  ((w.log : ℚ)/10^13) * ((mu n : ℚ)/100000) / 2

theorem total_le (w : DualInput) (n : ℕ) (h : (halfCos n).Away) (hw : w.boxes = []) :
    w.real.total n ((mu n : ℝ)/100000) 0 ≤ (qTotal w n : ℝ) := by
  simp only [Dual.total, qTotal, DualInput.real, hw, List.map_nil, List.sum_nil, add_zero,
    Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Rat.cast_ofNat,
    Rat.cast_sub, Rat.cast_one]
  exact sub_le_sub (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (sub_le_sub (sec_le n h) le_rfl) (by positivity)) (by norm_num)) le_rfl

def testPrices (n j : ℕ) (b : Bool) : Prop :=
  0 ≤ qD (input n j b) n ((priorD n j : ℚ) / 10000) b ∧
  0 ≤ qZ (input n j b) n ∧ qTotal (input n j b) n ≤ (target n j b : ℚ) / 10000

instance (n j : ℕ) (b : Bool) : Decidable (testPrices n j b) := by
  unfold testPrices
  infer_instance

def tests (n : ℕ) : Prop :=
  (halfCos n).Away ∧
  QI.allN (fun j ↦ decide (testPrices n j false ∧ testPrices n j true)) (stages n) = true

instance (n : ℕ) : Decidable (tests n) := by unfold tests; infer_instance

variable {n j : ℕ}

set_option maxRecDepth 12000 in
set_option maxHeartbeats 5000000 in
theorem all_prices (hn : n = 12 ∨ n = 14) : tests n := by
  rcases hn with rfl | rfl <;> decide +kernel

theorem totals (hn : n = 12 ∨ n = 14) (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    0 ≤ w.d n ((priorD n j : ℝ)/10000) 0 b ∧
    0 ≤ w.zeta n ∧ w.total n ((mu n : ℝ)/100000) 0 ≤ (target n j b : ℝ)/10000 := by
  have hx := (legal hn hj b).2
  obtain ⟨h, hs⟩ := all_prices hn
  obtain ⟨hf, ht⟩ := of_decide_eq_true (QI.allN_iff.mp hs j hj)
  have hv : testPrices n j b := by
    cases b
    · exact hf
    · exact ht
  obtain ⟨hd, hz, hT⟩ := hv
  have hd' := (Rat.cast_nonneg (K := ℝ)).mpr hd
  have hz' := (Rat.cast_nonneg (K := ℝ)).mpr hz
  have ht' := (total_le _ n h hx).trans (Rat.cast_le.mpr hT)
  rw [qD_eq _ _ _ _ hx, Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at hd'
  rw [qZ_eq] at hz'
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at ht'
  exact ⟨hd', hz', ht'⟩

end Erdos1045.Cone.Low

