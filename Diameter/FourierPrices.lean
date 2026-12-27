module

public import Diameter.FourierSplits

/-!
# Exact layer prices and outward rounded enclosures
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

open Cone Perimeter Real

def out : ℕ := 10^16

/-- Signed endpoints on the output grid. -/
structure Fixed where
  lo : ℤ
  hi : ℤ

def Fixed.interval (a : Fixed) : QI := ⟨(a.lo : ℚ)/out, (a.hi : ℚ)/out⟩

def Fixed.point (z : ℤ) : Fixed := ⟨z,z⟩

def narrow (p q : Ticks) (d : ℕ) : Fixed :=
  let l := p.quot (Ticks.exactNat d)
  let u := q.quot (Ticks.exactNat d)
  ⟨(l.lo : ℤ) - u.hi, (l.hi : ℤ) - u.lo⟩

theorem narrow_holds {p q : Ticks} {x y : ℝ} {d : ℕ} (hp : p.Holds x) (hq : q.Holds y)
    (hd : 0 < d) :
    (narrow p q d).interval.Holds ((x-y)/((d : ℝ)*out)) := by
  have h := (hp.quot (Ticks.exactNat_holds d) hd).cut (hq.quot (Ticks.exactNat_holds d) hd)
    (show 0 < out by decide)
  rw [← sub_div, div_div] at h
  exact h

def massNum (n k : ℕ) := if 2*k = n then 1 else 2

def lastNum (w : DualInput) (n k : ℕ) := if k = n/2 then w.far else 0

def edgeNum (w : DualInput) (k : ℕ) := if k = 1 then w.edge else 0

def logNum (w : DualInput) (n k : ℕ) := w.log * massNum n k * den

def targetNum (k : ℕ) (isU : Bool) := if isU && k == 1 then 2 * unit * den else 0

def x (w : DualInput) (n k : ℕ) := Fixed.point ((w.xiX k + lastNum w n k) * 1000)

def i (w : DualInput) (n k : ℕ) := Fixed.point ((w.xiI k + lastNum w n k) * 1000)

def e (w : DualInput) (n k : ℕ) : Fixed :=
  let a := accumulate n k w.splits
  narrow (Ticks.exactNat (n * (edgeNum w k * den + a.plus)))
    ((Ticks.exactNat (logNum w n k + n * lastNum w n k * den)).add (a.angular.scale n))
    (n * 10^21)

def t (w : DualInput) (n k : ℕ) (isU : Bool) : Fixed :=
  let a := accumulate n k w.splits
  narrow (Ticks.exactNat (logNum w n k))
    ((Ticks.exactNat (targetNum k isU)).add (a.entropy.scale n)) (n * 10^21)

variable {n k : ℕ} {w : DualInput}

theorem x_holds (w : DualInput) (n k : ℕ) : (x w n k).interval.Holds (w.real.x n k) := by
  change (QI.point _).Holds _
  convert QI.holds_point _ using 1
  simp only [x, Fixed.point, Dual.x, DualInput.real, out, lastNum]
  split <;> push_cast <;> ring

theorem i_holds (w : DualInput) (n k : ℕ) : (i w n k).interval.Holds (w.real.i n k) := by
  change (QI.point _).Holds _
  convert QI.holds_point _ using 1
  simp only [i, Fixed.point, Dual.i, DualInput.real, out, lastNum]
  split <;> push_cast <;> ring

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

theorem e_holds (hn : 0 < n) (hg : GridValid n) (hw : w.splits.all (splitOK n)) (k : ℕ) :
    (e w n k).interval.Holds (w.real.e n k) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  let a := accumulate n k w.splits
  have ha := (accumulate_holds hg hw k).1
  have h := narrow_holds (Ticks.exactNat_holds (n * (edgeNum w k * den + a.plus)))
    ((Ticks.exactNat_holds (logNum w n k + n * lastNum w n k * den)).add (ha.scale n))
    (show 0 < n * 10^21 by positivity)
  change (e w n k).interval.Holds _ at h
  convert h using 1
  rw [Dual.e, edge_eq, last_eq, log_eq]
  change _ - _ - _ + ((w.splits.map realSplit).map (Dual.splitE n k)).sum = _
  unfold a logNum unit den RegularGrid.D out
  push_cast
  field_simp
  ring

theorem t_holds (hn : 0 < n) (hg : GridValid n) (hw : w.splits.all (splitOK n))
    (k : ℕ) (isU : Bool) :
    (t w n k isU).interval.Holds (w.real.t n k (RegularGrid.price n) isU) := by
  have hn' : 0 < (n:ℝ) := by exact_mod_cast hn
  have ha := (accumulate_holds hg hw k).2
  have h := narrow_holds (Ticks.exactNat_holds (logNum w n k))
    ((Ticks.exactNat_holds (targetNum k isU)).add (ha.scale n))
    (show 0 < n * 10^21 by positivity)
  change (t w n k isU).interval.Holds _ at h
  convert h using 1
  rw [Dual.t, log_eq, target_eq]
  change _ - ((w.splits.map realSplit).map (Dual.splitT n k (RegularGrid.price n))).sum - _ = _
  unfold logNum unit den RegularGrid.D out
  push_cast
  field_simp
  ring

end Erdos1045.Spectral.Prices
