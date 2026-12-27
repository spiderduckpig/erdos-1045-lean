module

public import Diameter.FourierTicks
public import Diameter.ConeDualPrices
public import Diameter.RegularGridData

/-!
# The contributions of the split inequalities to a layer

A split adds one angular credit to its parent and debits its two children.
Coincident children are counted twice.
-/

@[expose] public section

namespace Erdos1045.Spectral.Prices

open Cone Perimeter Real

abbrev den : ℕ := RegularGrid.D
def unit : ℕ := 10^13

def s (n j : ℕ) := Ticks.two (RegularGrid.S n j)
def c (n j : ℕ) := Ticks.two (RegularGrid.C n j)
def m (n j : ℕ) := Ticks.exactNat (RegularGrid.M n j)

/-- Data used by the scalar replay, separate from the spectral matrix tests. -/
structure GridValid (n : ℕ) : Prop where
  s_holds : ∀ j ≤ n/2, (s n j).Holds (sin (angle n j) * den)
  c_holds : ∀ j ≤ n/2, (c n j).Holds (cos (angle n j) * den)
  s_pos : ∀ j ∈ layers n, 0 < (s n j).lo

theorem m_holds (n j : ℕ) : (m n j).Holds (RegularGrid.price n j * den) := by
  have hd : (den : ℝ) ≠ 0 := by norm_num [den, RegularGrid.D]
  rw [RegularGrid.price, div_mul_cancel₀ _ hd]
  exact Ticks.exactNat_holds _

abbrev Split := ℕ × ℕ × ℕ

def splitOK (n : ℕ) (p : Split) : Bool := decide (0 < p.2.1 ∧ p.2.1 < p.1 ∧ p.1 ≤ n/2)

def side (n k j h l v : ℕ) (f : ℕ → Ticks) : Ticks :=
  if k = h then (((s n h).mul (f l)).scale v).quot (s n j) else Ticks.exactNat 0

def debit (n k : ℕ) (p : Split) (f : ℕ → Ticks) : Ticks :=
  (side n k p.1 p.2.1 (p.1-p.2.1) p.2.2 f).add
    (side n k p.1 (p.1-p.2.1) p.2.1 p.2.2 f)

def credit (k : ℕ) (p : Split) : ℕ := if k = p.1 then p.2.2 * den else 0

structure Acc where
  plus : ℕ
  angular : Ticks
  entropy : Ticks

def accumulate (n k : ℕ) : List Split → Acc
  | [] => ⟨0,Ticks.exactNat 0,Ticks.exactNat 0⟩
  | a :: as =>
    let r := accumulate n k as
    ⟨credit k a + r.plus, (debit n k a (c n)).add r.angular,
      (debit n k a (m n)).add r.entropy⟩

noncomputable def realSplit (p : Split) : ℕ × ℕ × ℝ :=
  (p.1,p.2.1,p.2.2 / (10:ℝ)^13)

variable {n j h k l : ℕ}

theorem side_holds (hg : GridValid n) (hj : j ∈ layers n) (hh : h ≤ n/2)
    {f : ℕ → Ticks} {F : ℕ → ℝ} (hf : (f l).Holds (F l * den)) (k v : ℕ) :
    (side n k j h l v f).Holds ((v : ℝ) * den *
      (if k = h then sin (angle n h) / sin (angle n j) * F l else 0)) := by
  rw [side]
  split
  · have hq := (((hg.s_holds h hh).mul hf).scale v).quot
      (hg.s_holds j (mem_layers.mp hj).2) (hg.s_pos _ hj)
    have hd : (den : ℝ) ≠ 0 := by norm_num [den, RegularGrid.D]
    have he : (v : ℝ) * den * (sin (angle n h) / sin (angle n j) * F l) =
        v * (sin (angle n h)*den * (F l*den)) / (sin (angle n j)*den) := by
      have hs : sin (angle n j) ≠ 0 := by
        intro hz
        have hp := (hg.s_holds j (mem_layers.mp hj).2).1
        have hl : 0 < ((s n j).lo : ℝ) := by exact_mod_cast hg.s_pos _ hj
        rw [hz, zero_mul] at hp
        exact not_lt_of_ge hp hl
      field_simp
    rwa [he]
  · rw [mul_zero]
    exact Ticks.zero_holds

theorem debit_holds (hg : GridValid n) {p : Split} (hv : splitOK n p)
    {f : ℕ → Ticks} {F : ℕ → ℝ} (hf : ∀ j ≤ n/2, (f j).Holds (F j * den)) (k : ℕ) :
    (debit n k p f).Holds
      ((p.2.2 : ℝ) * den *
        (if k = p.2.1 then sin (angle n p.2.1) / sin (angle n p.1) * F (p.1-p.2.1) else 0) +
       (p.2.2 : ℝ) * den *
        (if k = p.1-p.2.1 then sin (angle n (p.1-p.2.1)) / sin (angle n p.1) * F p.2.1 else 0)) := by
  simp only [splitOK, decide_eq_true_eq] at hv
  have hj : p.1 ∈ layers n := mem_layers.mpr ⟨by omega, hv.2.2⟩
  exact (side_holds hg hj (by omega) (hf _ (by omega)) k p.2.2).add
    (side_holds hg hj (by omega) (hf _ (by omega)) k p.2.2)

theorem debit_angular (hg : GridValid n) {p : Split} (hv : splitOK n p) (k : ℕ) :
    (debit n k p (c n)).Holds
      ((credit k p : ℝ) - (unit : ℝ) * den * Dual.splitE n k (realSplit p)) := by
  have hu := debit_holds hg hv (F := fun j ↦ cos (angle n j)) hg.c_holds k
  have hp : (credit k p : ℝ) =
      (p.2.2 : ℝ) * den * (if k = p.1 then 1 else 0) := by
    rw [credit]
    split <;> simp
  rw [hp, Dual.splitE, realSplit, unit]
  convert hu using 1
  push_cast
  ring

theorem debit_entropy (hg : GridValid n) {p : Split} (hv : splitOK n p) (k : ℕ) :
    (debit n k p (m n)).Holds
      ((unit : ℝ) * den * Dual.splitT n k (RegularGrid.price n) (realSplit p)) := by
  have hu := debit_holds hg hv (f := m n) (F := RegularGrid.price n) (fun j _ ↦ m_holds n j) k
  rw [Dual.splitT, realSplit, unit]
  convert hu using 1
  push_cast
  ring

theorem accumulate_holds (hg : GridValid n) {ps : List Split} (hv : ps.all (splitOK n)) (k : ℕ) :
    let a := accumulate n k ps
    a.angular.Holds ((a.plus : ℝ) - (unit : ℝ) * den *
      ((ps.map realSplit).map (Dual.splitE n k)).sum) ∧
    a.entropy.Holds ((unit : ℝ) * den *
      ((ps.map realSplit).map (Dual.splitT n k (RegularGrid.price n))).sum) := by
  induction ps with
  | nil => simp [accumulate, Ticks.zero_holds]
  | cons p ps ih =>
    rw [List.all_cons, Bool.and_eq_true] at hv
    obtain ⟨he,ht⟩ := ih hv.2
    simp only [accumulate, List.map_cons, List.sum_cons, Nat.cast_add]
    constructor
    · convert (debit_angular hg hv.1 k).add he using 1
      ring
    · rw [mul_add]
      exact (debit_entropy hg hv.1 k).add ht

end Erdos1045.Spectral.Prices
