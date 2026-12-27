module

public import Diameter.StationarySineCheck
public import Diameter.StationaryOrder12

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order12

def slots (i : Fin 12) : Fin 12 := match i.val with
  | 0 => 2
  | 1 => 9
  | 2 => 3
  | 3 => 4
  | 4 => 10
  | 5 => 5
  | 6 => 11
  | 7 => 0
  | 8 => 6
  | 9 => 1
  | 10 => 7
  | 11 => 8
  | _ => 2

def slotIndices (i : Fin 12) : Fin 12 := match i.val with
  | 0 => 7
  | 1 => 9
  | 2 => 0
  | 3 => 2
  | 4 => 3
  | 5 => 5
  | 6 => 8
  | 7 => 10
  | 8 => 11
  | 9 => 1
  | 10 => 4
  | 11 => 6
  | _ => 7

def oriented (i : Fin 12) : Fin 12 × Fin 12 := match i.val with
  | 0 => (9, 2)
  | 1 => (9, 3)
  | 2 => (10, 3)
  | 3 => (10, 4)
  | 4 => (10, 5)
  | 5 => (11, 5)
  | 6 => (11, 6)
  | 7 => (0, 6)
  | 8 => (1, 6)
  | 9 => (1, 7)
  | 10 => (2, 7)
  | 11 => (2, 8)
  | _ => (9, 2)

def angleNum (i : ℕ) : ℕ := match i with
  | 0 => 0
  | 1 => 26184052483490
  | 2 => 52368104966993
  | 3 => 78543930043421
  | 4 => 104719755119634
  | 5 => 130903807603149
  | 6 => 157087860086671
  | 7 => 183263685163016
  | 8 => 209439510239305
  | 9 => 235623562722829
  | 10 => 261807615206348
  | 11 => 287983440282643
  | _ => 0

def slotOrder : Equiv.Perm (Fin 12) where
  toFun := slots
  invFun := slotIndices
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def t0 (i : ℕ) : ℝ := (angleNum i : ℝ) / 100000000000000

def layout : Layout 12 := ⟨slotOrder, oriented, fun k => (angleNum k : ℚ) / 100000000000000⟩

theorem valid : layout.Valid edges := by decide +kernel

theorem fits : layout.Fits [1, 1, 2, 1, 1, 2, 1, 1, 2] := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem angles_checked : layout.checkAngles center = true := by decide +kernel

def seed : Sine.Seed (points root) [1, 1, 2, 1, 1, 2, 1, 1, 2] :=
  layout.seed stationary valid fits root_mem angles_checked

theorem t_near (i : ℕ) (hi : i < 12) : |seed.t i - t0 i| ≤ 1/10^9 := by
  have h := layout.t_near stationary valid root_mem angles_checked i hi
  change |seed.t i - (((angleNum i : ℚ) / 100000000000000 : ℚ) : ℝ)| ≤ _ at h
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at h
  exact h

theorem seed_slots : seed.σ = slotOrder := rfl

theorem seed_direct : seed.reflect = false := rfl

end Erdos1045.Stationary.Order12
