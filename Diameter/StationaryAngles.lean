module

public import Diameter.StationaryBoxes
public import Diameter.SecantLocalization
import Diameter.BuildAfterStationaryCenter80

/-! # Rotation and sine energy certificates for the balanced reference -/

@[expose] public section

noncomputable section

open Complex Metric
open scoped ComplexConjugate

namespace Erdos1045.Stationary.Grid

variable {n m : ℕ} [NeZero m]

/-- A uniform spectral bound reduces the reference test to a sum of squares. -/
theorem energy_le_sq (X : Fin m → ℝ) :
    Secant.energy Secant.gridWeight X ≤ 2 * (m : ℝ)^2 * ∑ i, X i ^ 2 := by
  let f := Secant.onGrid X
  have he : ∑ i, X i ^ 2 = (m : ℝ) * ∑ k, ‖Spectral.hat f k‖ ^ 2 := by
    rw [← Spectral.parseval]
    refine Fintype.sum_equiv (ZMod.finEquiv m).toEquiv _ _ fun i => ?_
    simp [f, Secant.onGrid, Real.norm_eq_abs, sq_abs]
  have hb : ∑ k : ZMod m, (k.val : ℝ) * (m - (k.val : ℝ)) * ‖Spectral.hat f k‖ ^ 2 ≤
      (m : ℝ)^2 / 4 * ∑ k, ‖Spectral.hat f k‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun k _ => mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith only [sq_nonneg ((m:ℝ) - 2 * k.val)]
  rw [Secant.energy_grid, Spectral.energy_eq_sum, he]
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hb
    (show 0 ≤ (m:ℝ) / 2 by positivity)) (by norm_num : (0:ℝ) ≤ 16)).trans_eq (by ring)

def phaseBox (n k : ℕ) : CQI :=
  (CQI.cisPi ((k:ℚ)/n) 32).round (10^12)

theorem holds_phaseBox (n k : ℕ) :
    (phaseBox n k).Holds (Spectral.phase n k) := by
  have h := (CQI.holds_cisPi ((k:ℚ)/n) 32).round (10^12) (by decide)
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_natCast,
    show (k:ℝ)/n * Real.pi = Real.pi * k / n by ring] at h
  exact h

def gridBox (i : Fin n) := phaseBox n (i.val + i.val)

theorem holds_gridBox [NeZero n] (i : Fin n) : (gridBox i).Holds (Secant.grid i) := by
  rw [Secant.grid_phase, ← Spectral.phase_add]
  exact holds_phaseBox _ _

def midBox (i : Fin m) := phaseBox (2*m) (i.val + i.val + 1)

theorem holds_midBox (i : Fin m) : (midBox i).Holds (Secant.mid i) := by
  rw [Secant.mid, Secant.grid_phase, ← Spectral.phase_add, ← Spectral.phase_add]
  exact holds_phaseBox _ _

def diameterBox (Y : Input n) (i j : Fin n) : CQI :=
  (vertexBox Y i - vertexBox Y j).scale (QI.point (1/2))

def matchBox (Y : Input (2*m)) (i : Fin m) : CQI :=
  let k := Secant.slot i
  diameterBox Y k (k + Word.half m) * (gridBox k).conj

def crossBox (s : Fin (2*m) → Bool) (Y : Input (2*m)) (i : Fin m) : CQI :=
  let p := Word.crossing s (Secant.slot i)
  diameterBox Y p.1 p.2 * (midBox i).conj

theorem holds_diameterBox {Y : Input n} {x : State n} (hx : x ∈ closedBall (decode Y) radius)
    (i j : Fin n) : (diameterBox Y i j).Holds ((points x i - points x j) / 2) := by
  have h := ((holds_vertexBox hx i).sub (holds_vertexBox hx j)).scale (QI.holds_point (1/2))
  rw [Rat.cast_div, Rat.cast_one, Rat.cast_ofNat, ofReal_div, ofReal_one, ofReal_ofNat,
    one_div (2:ℂ), inv_mul_eq_div] at h
  exact h

variable {Y : Input (2*m)} {x : State (2*m)} {s : Fin (2*m) → Bool}

theorem holds_matchBox (hx : x ∈ closedBall (decode Y) radius) (i : Fin m) :
    (matchBox Y i).Holds (Secant.matched Secant.grid (points x) i) :=
  (holds_diameterBox hx (Secant.slot i) (Secant.slot i + Word.half m)).mul
    (holds_gridBox (Secant.slot i)).conj

theorem holds_crossBox (hx : x ∈ closedBall (decode Y) radius) (s : Fin (2*m) → Bool) (i : Fin m) :
    (crossBox s Y i).Holds (Secant.crossed s Secant.mid (points x) i) :=
  (holds_diameterBox hx (Word.crossing s (Secant.slot i)).1
    (Word.crossing s (Secant.slot i)).2).mul (holds_midBox i).conj

def checkRotation (s : Fin (2*m) → Bool) (Y : Input (2*m)) : Bool :=
  onFin fun i =>
    let p := matchBox Y i
    let q := crossBox s Y i
    decide (99981/100000 ≤ p.re.lo ∧
      99981/100000 ≤ (q * p.conj).re.lo ∧
      99981/100000 ≤ (q * (matchBox Y (i+1)).conj).re.lo)

theorem rotation_cos {a : QI} {x : ℝ} (ha : a.Holds x) (hl : 99981/100000 ≤ a.lo) :
    Real.cos 0.02 ≤ x := by
  have hc := ((QI.holds_point (1/50)).cos 10).2
  have he : ((QI.point (1/50)).cos 10).hi ≤ 99981/100000 := by decide +kernel
  have hangle : (((1/50 : ℚ) : ℝ)) = 0.02 := by norm_num
  rw [hangle] at hc
  exact hc.trans ((Rat.cast_le.mpr (he.trans hl)).trans ha.1)

theorem rotations (hx : x ∈ closedBall (decode Y) radius)
    (h : checkRotation s Y = true) :
    Secant.Rotations s Secant.grid Secant.mid (points x) 0.02 0.02 := by
  have hp (i : Fin m) : 99981/100000 ≤ (matchBox Y i).re.lo ∧
      99981/100000 ≤ (crossBox s Y i * (matchBox Y i).conj).re.lo ∧
      99981/100000 ≤ (crossBox s Y i * (matchBox Y (i+1)).conj).re.lo :=
    of_decide_eq_true (onFin_sound h i)
  refine ⟨by norm_num, by norm_num, by linarith [Real.pi_gt_three], ?_, ?_, ?_⟩
  · exact fun i => rotation_cos (holds_matchBox hx i).1 (hp i).1
  · exact fun i => rotation_cos ((holds_crossBox hx s i).mul
      (holds_matchBox hx i).conj).1 (hp i).2.1
  · exact fun i => rotation_cos ((holds_crossBox hx s i).mul
      (holds_matchBox hx (i+1)).conj).1 (hp i).2.2

def energyTick (Y : Input (2*m)) (i : Fin m) : ℤ :=
  (matchBox Y i).im.sq.ceilHi (10^24)

def checkEnergy (Y : Input (2*m)) : Bool :=
  decide ((m:ℤ)^2 * sumInt (energyTick Y) ≤ 10^22)

theorem reference_energy (hx : x ∈ closedBall (decode Y) radius)
    (h : checkEnergy Y = true) :
    Secant.energy Secant.gridWeight (Secant.tangent Secant.grid (points x)) ≤ 2 * 0.10^2 := by
  let T := Secant.tangent Secant.grid (points x)
  have ht (i : Fin m) : T i ^ 2 * 10^24 ≤ (energyTick Y i : ℝ) := by
    have h₁ := ((holds_matchBox hx i).2.sq.scaled (10^24)).2
    rw [Nat.cast_pow, Nat.cast_ofNat] at h₁
    exact h₁
  have hu : (m:ℤ)^2 * sumInt (energyTick Y) ≤ 10^22 := of_decide_eq_true h
  rw [sumInt_eq] at hu
  have hu' : (m:ℝ)^2 * ∑ i, (energyTick Y i : ℝ) ≤ 10^22 := by exact_mod_cast hu
  have ht' := Finset.sum_le_sum (s := Finset.univ) (fun i _ => ht i)
  rw [← Finset.sum_mul] at ht'
  have he := (mul_le_mul_of_nonneg_left ht' (sq_nonneg (m:ℝ))).trans hu'
  refine (energy_le_sq T).trans ?_
  linarith only [he]

end Erdos1045.Stationary.Grid
