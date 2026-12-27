module

public import Diameter.StationarySineCheck
public import Diameter.StationaryOrder8
import Diameter.BuildAfterStationaryCenter48

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order8

def slots (i : Fin 8) : Fin 8 := match i.val with
  | 0 => 1
  | 1 => 6
  | 2 => 2
  | 3 => 3
  | 4 => 7
  | 5 => 0
  | 6 => 4
  | 7 => 5
  | _ => 1

def slotIndices (i : Fin 8) : Fin 8 := match i.val with
  | 0 => 5
  | 1 => 0
  | 2 => 2
  | 3 => 3
  | 4 => 6
  | 5 => 7
  | 6 => 1
  | 7 => 4
  | _ => 5

def oriented (i : Fin 8) : Fin 8 × Fin 8 := match i.val with
  | 0 => (6, 1)
  | 1 => (6, 2)
  | 2 => (7, 2)
  | 3 => (7, 3)
  | 4 => (7, 4)
  | 5 => (0, 4)
  | 6 => (1, 4)
  | 7 => (1, 5)
  | _ => (6, 1)

def angleNum (i : ℕ) : ℕ := match i with
  | 0 => 0
  | 1 => 39888779927268
  | 2 => 79777559854597
  | 3 => 116927027128521
  | 4 => 153459245250364
  | 5 => 196968412606833
  | 6 => 240477579963262
  | 7 => 277009798085242
  | _ => 0

def slotOrder : Equiv.Perm (Fin 8) where
  toFun := slots
  invFun := slotIndices
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def t0 (i : ℕ) : ℝ := (angleNum i : ℝ) / 100000000000000

def layout : Layout 8 := ⟨slotOrder, oriented, fun k => (angleNum k : ℚ) / 100000000000000⟩

theorem valid : layout.Valid edges := by decide +kernel

theorem fits : layout.Fits [1, 1, 2, 2, 2] := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem angles_checked : layout.checkAngles center = true := by decide +kernel

def seed : Sine.Seed (points root) [1, 1, 2, 2, 2] :=
  layout.seed stationary valid fits root_mem angles_checked

theorem t_near (i : ℕ) (hi : i < 8) : |seed.t i - t0 i| ≤ 1/10^9 := by
  have h := layout.t_near stationary valid root_mem angles_checked i hi
  change |seed.t i - (((angleNum i : ℚ) / 100000000000000 : ℚ) : ℝ)| ≤ _ at h
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at h
  exact h

theorem seed_slots : seed.σ = slotOrder := rfl

theorem seed_direct : seed.reflect = false := rfl

end Erdos1045.Stationary.Order8
