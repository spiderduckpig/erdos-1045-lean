module

public import Diameter.StationarySineCheck
public import Diameter.StationaryOrder14

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order14

def slots (i : Fin 14) : Fin 14 := match i.val with
  | 0 => 2
  | 1 => 10
  | 2 => 3
  | 3 => 11
  | 4 => 4
  | 5 => 5
  | 6 => 12
  | 7 => 6
  | 8 => 13
  | 9 => 0
  | 10 => 7
  | 11 => 1
  | 12 => 8
  | 13 => 9
  | _ => 2

def slotIndices (i : Fin 14) : Fin 14 := match i.val with
  | 0 => 9
  | 1 => 11
  | 2 => 0
  | 3 => 2
  | 4 => 4
  | 5 => 5
  | 6 => 7
  | 7 => 10
  | 8 => 12
  | 9 => 13
  | 10 => 1
  | 11 => 3
  | 12 => 6
  | 13 => 8
  | _ => 9

def oriented (i : Fin 14) : Fin 14 × Fin 14 := match i.val with
  | 0 => (10, 2)
  | 1 => (10, 3)
  | 2 => (11, 3)
  | 3 => (11, 4)
  | 4 => (12, 4)
  | 5 => (12, 5)
  | 6 => (12, 6)
  | 7 => (13, 6)
  | 8 => (13, 7)
  | 9 => (0, 7)
  | 10 => (1, 7)
  | 11 => (1, 8)
  | 12 => (2, 8)
  | 13 => (2, 9)
  | _ => (10, 2)

def angleNum (i : ℕ) : ℕ := match i with
  | 0 => 0
  | 1 => 22571954637588
  | 2 => 44997381215119
  | 3 => 67422807792647
  | 4 => 89994762430216
  | 5 => 111927447567389
  | 6 => 133933078744787
  | 7 => 157139584327820
  | 8 => 178870402480994
  | 9 => 202077013894683
  | 10 => 225283625308214
  | 11 => 247014443461384
  | 12 => 270220949044395
  | 13 => 292226580222001
  | _ => 0

def slotOrder : Equiv.Perm (Fin 14) where
  toFun := slots
  invFun := slotIndices
  left_inv := by intro i; fin_cases i <;> rfl
  right_inv := by intro i; fin_cases i <;> rfl

def t0 (i : ℕ) : ℝ := (angleNum i : ℝ) / 100000000000000

def layout : Layout 14 := ⟨slotOrder, oriented, fun k => (angleNum k : ℚ) / 100000000000000⟩

theorem valid : layout.Valid edges := by decide +kernel

theorem fits : layout.Fits [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] := by decide +kernel

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 9000 in
theorem angles_checked : layout.checkAngles center = true := by decide +kernel

def seed : Sine.Seed (points root) [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] :=
  layout.seed stationary valid fits root_mem angles_checked

theorem t_near (i : ℕ) (hi : i < 14) : |seed.t i - t0 i| ≤ 1/10^9 := by
  have h := layout.t_near stationary valid root_mem angles_checked i hi
  change |seed.t i - (((angleNum i : ℚ) / 100000000000000 : ℚ) : ℝ)| ≤ _ at h
  rw [Rat.cast_div, Rat.cast_natCast, Rat.cast_ofNat] at h
  exact h

theorem seed_slots : seed.σ = slotOrder := rfl

theorem seed_direct : seed.reflect = false := rfl

end Erdos1045.Stationary.Order14
