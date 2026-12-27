module

public import Diameter.Defs
public import Diameter.IntervalPotentialDigits
public import Diameter.FiltersPrices
public import Diameter.FiltersSamples
public import Diameter.MatrixPackedCheck
public import Mathlib.Data.Nat.Dist
import Diameter.BuildAfterFourierExtract

@[expose] public section

namespace Erdos1045.Filters.Potential

open Grid SecantMatrix SecantMatrix.Packed

def key {α : Type} (f : ℕ → α) : ℕ → α
  | 0 => f 0
  | j+1 => f (j+1)

theorem key_eq {α : Type} (f : ℕ → α) : key f = f := by
  funext i
  cases i <;> rfl

def rate (m : ℕ) : ℕ := if m = 32 then 100000 else 1000
def divBy (m : ℕ) : ℤ := 1000000000000 * (rate m : ℤ)
def weight (m : ℕ) (_t : Tables) (i : ℕ) : ℤ := key (coeff m) i

def good (m : ℕ) (t : Tables) (i : ℕ) : Prop :=
  |weight m t i| ≤ 100000000000000 ∧
  |divBy m * weight m t i - dot (2*m) i t| + radius (2*m) i t ≤ 200 * divBy m

instance (m : ℕ) (t : Tables) (i : ℕ) : Decidable (good m t i) := by
  unfold good
  infer_instance

def floorScale (m : ℕ) : ℤ := (Grid.amp (2*m)).floorLo (8000000000000 * m)
noncomputable def scale (m : ℕ) : ℝ := 8000000000000 * m * Box.amplitude (2*m)

def valid (m : ℕ) (t : Tables) : Prop :=
  0 < floorScale m ∧ m ≤ 63 ∧ allRows (fun i => decide (good m t i)) m = true ∧
  allRows (fun j => decide (row m j =
    encode 18446744073709551616 m (fun i => weight m t (Nat.dist j i)))) m = true

instance (m : ℕ) (t : Tables) : Decidable (valid m t) := by unfold valid; infer_instance

variable {m : ℕ} {t : Tables}

theorem floor_le (h : tablesCheck (2*m) (rate m) t = true) : (floorScale m : ℝ) ≤ scale m := by
  have hp := of_decide_eq_true ((Bool.and_eq_true _ _).mp h).1
  have hv := ((Grid.amp_holds (n := 2*m) hp).scaled (8000000000000*m)).1
  unfold scale floorScale
  push_cast at hv
  rw [mul_comm (Box.amplitude (2*m))] at hv
  exact hv

theorem valid.good_at (h : valid m t) {i : ℕ} (hi : i < m) : good m t i :=
  of_decide_eq_true (allRows_sound h.2.2.1 i hi)

theorem good.close {i : ℕ} (g : good m t i) (hm : 0 < m)
    (h : tablesCheck (2*m) (rate m) t = true) :
    |(weight m t i : ℝ) - 1000000000000 * coefficient m i| ≤ 200 := by
  have ha : |(divBy m : ℝ) * weight m t i - dot (2*m) i t| +
      (radius (2*m) i t : ℝ) ≤ 200 * (divBy m : ℝ) := by exact_mod_cast g.2
  have hd := dot_error hm h i
  have he := (abs_sub_le ((divBy m : ℝ) * weight m t i) (dot (2*m) i t : ℝ) _).trans
    ((add_le_add le_rfl hd).trans ha)
  have hp : (0:ℝ) < divBy m := by
    unfold divBy rate
    split <;> norm_num
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp, mul_sub, mul_comm _ (200:ℝ)]
  have hw : (divBy m:ℝ) * (1000000000000 * coefficient m i) =
      (unit:ℝ)^2 * (rate m * coefficient m i) := by
    unfold divBy unit
    push_cast
    ring
  rw [hw]
  exact he

def bit (x i : ℕ) : ℤ := if x.testBit i then -1 else 1

def slab (m : ℕ) (t : Tables) (j i : ℕ) : ℤ := weight m t (Nat.dist j i)

def payload (m x : ℕ) : ℤ :=
  productRow m (fun _ => bit x) (row m) 0 +
    encode 18446744073709551616 m (fun _ => 9223372036854775808)

def value (m : ℕ) (_t : Tables) (x : ℕ) : ℕ → ℤ :=
  key fun i => bit x i * (read 18446744073709551616 (payload m x) i - 9223372036854775808)

theorem bit_abs (x i : ℕ) : |bit x i| = 1 := by unfold bit; split <;> norm_num

theorem value_eq (h : valid m t) (x : ℕ) {i : ℕ} (hi : i < m) :
    value m t x i = bit x i * sumZ (fun j => bit x j * weight m t (Nat.dist j i)) m := by
  rw [value, key_eq]
  have hm : (m : ℤ) ≤ 63 := by exact_mod_cast h.2.1
  congr 1
  change fetch 18446744073709551616 9223372036854775808 m m (fun _ => bit x) (row m) 0 i = _
  apply fetch_eq (A := fun _ => bit x) (B := slab m t) (a := 1) (d := 100000000000000)
    (by decide) (by omega) (by omega) _ _
    (fun j hj => of_decide_eq_true (allRows_sound h.2.2.2 j hj)) hi
  · exact fun j _ => (bit_abs x j).le
  · intro j hj k hk
    exact (h.good_at (i := Nat.dist j k) (by unfold Nat.dist; omega)).1

end Erdos1045.Filters.Potential
