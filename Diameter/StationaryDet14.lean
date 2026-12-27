module

public import Diameter.StationaryDet
public import Diameter.StationarySine14

@[expose] public section

noncomputable section

namespace Erdos1045.Stationary.Order14

open Sine

theorem corner_left_eq :
    cornerVector [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] seed.t (0:Fin 13) = -ray (seed.t 1) := by
  have h : Coeff.prefix [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2].length 1 = -1 := by decide +kernel
  change (Coeff.prefix [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2].length 1 : ℂ) * ray (seed.t 1) = _
  rw [h]
  norm_num

theorem corner_right_eq :
    cornerVector [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] seed.t (1:Fin 13) = ray (seed.t 2) := by
  have h : Coeff.prefix [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2].length 2 = 1 := by decide +kernel
  change (Coeff.prefix [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2].length 2 : ℂ) * ray (seed.t 2) = _
  rw [h]
  norm_num

theorem corner_left : ‖cornerVector [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] seed.t (0:Fin 13)‖ = 1 := by
  rw [corner_left_eq,norm_neg,norm_ray]

theorem corner_right : ‖cornerVector [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] seed.t (1:Fin 13)‖ = 1 := by
  rw [corner_right_eq,norm_ray]

theorem corner_det : 1/10 ≤ |planeDet
    (cornerVector [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] seed.t (0:Fin 13))
    (cornerVector [1, 1, 1, 1, 2, 1, 1, 2, 1, 1, 2] seed.t (1:Fin 13))| := by
  rw [corner_left_eq,corner_right_eq]
  have h₁ := abs_le.mp (t_near 1 (by decide))
  have h₂ := abs_le.mp (t_near 2 (by decide))
  norm_num [t0,angleNum] at h₁ h₂
  exact first_corners (by linarith only [h₁.2,h₂.1]) (by linarith only [h₁.1,h₂.2])

end Erdos1045.Stationary.Order14
