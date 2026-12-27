module

public import Diameter.StationarySineCheck
public import Diameter.StationaryOrder10

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order10

def slots (i : Fin 10) : Fin 10 := match i.val with
  | 0 => 8
  | 1 => 4
  | 2 => 9
  | 3 => 0
  | 4 => 5
  | 5 => 1
  | 6 => 6
  | 7 => 7
  | 8 => 2
  | 9 => 3
  | _ => 8

def slotIndices (i : Fin 10) : Fin 10 := match i.val with
  | 0 => 3
  | 1 => 5
  | 2 => 8
  | 3 => 9
  | 4 => 1
  | 5 => 4
  | 6 => 6
  | 7 => 7
  | 8 => 0
  | 9 => 2
  | _ => 3

def oriented (i : Fin 10) : Fin 10 × Fin 10 := match i.val with
  | 0 => (4, 8)
  | 1 => (4, 9)
  | 2 => (5, 9)
  | 3 => (5, 0)
  | 4 => (5, 1)
  | 5 => (6, 1)
  | 6 => (6, 2)
  | 7 => (7, 2)
  | 8 => (8, 2)
  | 9 => (8, 3)
  | _ => (4, 8)

def angleNum (i : ℕ) : ℕ := match i with
  | 0 => 0
  | 1 => 29673007906065
  | 2 => 63174972600171
  | 3 => 92507985554816
  | 4 => 121840998509693
  | 5 => 155342963203749
  | 6 => 185015971109787
  | 7 => 217318339384793
  | 8 => 249587618234393
  | 9 => 281856897083803
  | _ => 0

def slotOrder : Equiv.Perm (Fin 10) where
  toFun := slots
  invFun := slotIndices
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def t0 (i : ℕ) : ℝ := (angleNum i : ℝ) / 100000000000000

def layout : Layout 10 := ⟨slotOrder, oriented, fun k => (angleNum k : ℚ) / 100000000000000⟩

theorem valid : layout.Valid edges := by decide +kernel

theorem fits : layout.Fits [1, 1, 2, 1, 1, 2, 2] := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem angles_checked : layout.checkAngles center = true := by decide +kernel

def seed : Sine.Seed (points root) [1, 1, 2, 1, 1, 2, 2] :=
  layout.seed stationary valid fits root_mem angles_checked

theorem t_near (i : ℕ) (hi : i < 10) : |seed.t i - t0 i| ≤ 1/10^9 := by
  have h := layout.t_near stationary valid root_mem angles_checked i hi
  change |seed.t i - (((angleNum i : ℚ) / 100000000000000 : ℚ) : ℝ)| ≤ _ at h
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at h
  exact h

theorem seed_slots : seed.σ = slotOrder := rfl

theorem seed_direct : seed.reflect = false := rfl

end Erdos1045.Stationary.Order10
