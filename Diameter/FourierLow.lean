module

public import Diameter.FourierLowCheck
public import Diameter.FourierLowGrid
public import Diameter.SecantRectangle
import Diameter.BuildAfterFrozenValue

/-!
# Scalar soundness for the short cone chains

Each parent and both children of a split are read from the larger grid.
Changing the indices leaves the sine ratios, angular credits and entropy
charges unchanged.
-/

@[expose] public section

namespace Erdos1045.Cone.Low

open Perimeter Spectral.Prices Real

namespace Rect

variable {n j k : ℕ} {w : DualInput}

private theorem grid (hn : n = 12 ∨ n = 14) : GridValid (2*n) where
  s_holds _ hj := Ticks.two_holds (RegularGrid.S_spec (even_two_mul n) (by omega) (by omega) hj)
  c_holds _ hj := Ticks.two_holds (RegularGrid.C_spec (even_two_mul n) (by omega) (by omega) hj)
  s_pos _ hj := RegularGrid.S_pos (even_two_mul n) (by omega) (by omega) hj

private theorem twiceE (n k : ℕ) (p : Split) :
    Dual.splitE (2*n) (2*k) (realSplit (twice p)) = Dual.splitE n k (realSplit p) := by
  simp [Dual.splitE, realSplit, twice, ← Nat.mul_sub, double_angle]
  left
  split_ifs <;> simp_all

private theorem twiceT (n k : ℕ) (p : Split) :
    Dual.splitT (2*n) (2*k) (RegularGrid.price (2*n)) (realSplit (twice p)) =
      Dual.splitT n k (price n) (realSplit p) := by
  simp [Dual.splitT, realSplit, twice, ← Nat.mul_sub, double_angle, price]
  left
  split_ifs <;> simp_all

theorem costs_holds (hg : GridValid (2*n)) (hw : (w.splits.map twice).all (splitOK (2*n))) (k : ℕ) :
    let a := costs w n k
    a.angular.Holds ((a.plus : ℝ) - (unit : ℝ) * den *
      ((w.splits.map realSplit).map (Dual.splitE n k)).sum) ∧
    a.entropy.Holds ((unit : ℝ) * den *
      ((w.splits.map realSplit).map (Dual.splitT n k (price n))).sum) := by
  have h := accumulate_holds hg hw (2*k)
  simpa only [costs, List.map_map, Function.comp_def, twiceE, twiceT] using h

private theorem mass_eq (n k : ℕ) : Dual.mass n k = (massNum n k : ℝ) / n := by
  unfold Dual.mass massNum weight
  split <;> norm_num

private theorem edge_eq (w : DualInput) (k : ℕ) :
    (if k = 1 then w.real.edge else 0) = (edgeNum w k : ℝ) / unit := by
  unfold DualInput.real unit edgeNum
  split <;> norm_num

private theorem last_eq (w : DualInput) (n k : ℕ) :
    (if k = n/2 then w.real.far else 0) = (lastNum w n k : ℝ) / unit := by
  unfold DualInput.real unit lastNum
  split <;> norm_num

private theorem log_eq (w : DualInput) (n k : ℕ) :
    w.real.log * Dual.mass n k = (w.log : ℝ) / unit * ((massNum n k : ℝ) / n) := by
  rw [mass_eq, DualInput.real, unit]
  norm_num

private theorem target_eq (isU : Bool) (n k : ℕ) :
    (if isU = true ∧ k = 1 then 2 / (n : ℝ) else 0) =
      (targetNum k isU : ℝ) / ((n : ℝ) * unit * den) := by
  simp only [targetNum, Bool.and_eq_true, beq_iff_eq]
  split
  · push_cast
    unfold unit den RegularGrid.D
    push_cast
    ring
  · simp

theorem angular_holds (hn : 0 < n) (hg : GridValid (2*n)) (hw : (w.splits.map twice).all (splitOK (2*n))) (k : ℕ) :
    (angular w n k).interval.Holds (w.real.e n k) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := costs w n k
  have ha := (costs_holds hg hw k).1
  have h := narrow_holds (Ticks.exactNat_holds (n * (edgeNum w k * den + a.plus)))
    ((Ticks.exactNat_holds (logNum w n k + n * lastNum w n k * den)).add (ha.scale n))
    (show 0 < n * 10^21 by positivity)
  change (angular w n k).interval.Holds _ at h
  convert h using 1
  rw [Dual.e, edge_eq, last_eq, log_eq]
  change _ - _ - _ + ((w.splits.map realSplit).map (Dual.splitE n k)).sum = _
  unfold a logNum unit den RegularGrid.D out
  push_cast
  field_simp
  ring

theorem entropy_holds (hn : 0 < n) (hg : GridValid (2*n)) (hw : (w.splits.map twice).all (splitOK (2*n)))
    (k : ℕ) (isU : Bool) :
    (entropy w n k isU).interval.Holds (w.real.t n k (price n) isU) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha := (costs_holds hg hw k).2
  have h := narrow_holds (Ticks.exactNat_holds (logNum w n k))
    ((Ticks.exactNat_holds (targetNum k isU)).add (ha.scale n))
    (show 0 < n * 10^21 by positivity)
  change (entropy w n k isU).interval.Holds _ at h
  convert h using 1
  rw [Dual.t, log_eq, target_eq]
  change _ - ((w.splits.map realSplit).map (Dual.splitT n k (price n))).sum - _ = _
  unfold logNum unit den RegularGrid.D out
  push_cast
  field_simp
  ring

theorem radial_holds (hg : GridValid (2*n)) (hk : k ∈ layers n) (u : ℕ) :
    (radial n k u).interval.Holds (Dual.capRadius n k u) := by
  have hd : (den : ℝ) ≠ 0 := by norm_num [den, RegularGrid.D]
  have ho : 0 < out := by decide
  obtain ⟨h₁,h₂⟩ := mem_layers.mp hk
  have hk' : 2*k ∈ layers (2*n) := mem_layers.mpr ⟨by omega,by omega⟩
  have hbase := diameter_holds hg hk'
  rw [double_angle] at hbase
  have hp : (radiusBox n k u).Holds (Dual.capRadius n k u * out) := by
    simp only [radiusBox, Dual.capRadius]
    split
    · exact hbase
    rw [min_mul_of_nonneg _ _ (by positivity : (0:ℝ) ≤ out)]
    apply hbase.cap
    have hv := ((length_holds k u).mul (hg.s_holds (2*1) (by omega))).quot
      (hg.s_holds (2*k) (by omega)) (hg.s_pos _ hk')
    rw [double_angle, double_angle] at hv
    convert hv using 1
    rw [← mul_assoc, mul_div_mul_right _ _ hd]
    ring
  have he := hp.box ho
  rw [mul_div_cancel_right₀ _ (by positivity : (out : ℝ) ≠ 0)] at he
  simpa only [Fixed.interval, radial, Rat.cast_intCast, Int.cast_natCast, Ticks.box] using he

theorem get (hn : n = 12 ∨ n = 14) (hj : j < stages n) (b : Bool) (hk : k ∈ layers n) :
    let w := input n j b
    (w.splits.map twice).all (splitOK (2*n)) = true ∧ ang n j k ≤ 157 ∧
    Secant.Rectangle.Check (x w n k).interval (i w n k).interval (angular w n k).interval
      (entropy w n k b).interval (radial n k (priorU n j)).interval
      (height (ang n j k)).interval = true := by
  have hr : check n = true := by rcases hn with rfl|rfl <;> [exact check12; exact check14]
  rw [check, List.all_eq_true] at hr
  have hh := hr j (List.mem_range.mpr hj)
  rw [Bool.and_eq_true] at hh
  have hs : row n j b = true := by cases b <;> [exact hh.1; exact hh.2]
  simp only [row, Bool.and_eq_true, List.all_eq_true] at hs
  obtain ⟨hl,hu⟩ := mem_layers.mp hk
  obtain _|k := k
  · omega
  have hc := hs.2 k (List.mem_range.mpr (by omega))
  rw [cell, Bool.and_eq_true, decide_eq_true_eq] at hc
  exact ⟨List.all_eq_true.mpr hs.1,hc⟩

end Rect

theorem scalars {n j : ℕ} [NeZero n] (hn : n = 12 ∨ n = 14) (hj : j < stages n) (b : Bool) :
    let w := (input n j b).real
    ∀ k ∈ layers n, Scalar (w.x n k) (w.i n k) (w.e n k) (w.t n k (price n) b)
      (Dual.capRadius n k (priorU n j)) (Dual.capHeight (ang n j k)) := by
  intro w k hk
  have hg := Rect.grid hn
  obtain ⟨hw,hb,hc⟩ := Rect.get hn hj b hk
  exact Secant.Rectangle.sound (x_holds _ _ _) (i_holds _ _ _)
    (Rect.angular_holds (by omega) hg hw _) (Rect.entropy_holds (by omega) hg hw _ b)
    (Rect.radial_holds hg hk _) (height_holds hb) hc

end Erdos1045.Cone.Low
