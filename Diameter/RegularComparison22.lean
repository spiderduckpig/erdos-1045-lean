module

public import Diameter.Defs
public import Diameter.RegularNegative22
public import Diameter.WordGridRegion
public import Diameter.WordJointConclusion
import Diameter.BuildAfterSecantClose106

@[expose] public section

namespace Erdos1045.Secant.Order22

open Stationary.Order22 (root)

theorem gridWinner :
    Word.GridWinner 11 root (priceL 112) (priceK 112) 0.02 0.10 := by
  have ht : (GridAngle.table (2 * 11)).tau = tau := by decide +kernel
  have hd : (GridAngle.table (2 * 11)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [ht, hd]
  exact winner

theorem gridLoser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 11 code := by
  have ht : (GridAngle.table (2 * 11)).tau = tau := by decide +kernel
  have hd : (GridAngle.table (2 * 11)).delta = delta := by decide +kernel
  unfold Word.GridLoser
  rw [ht, hd]
  obtain ⟨z, hf, he⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion hc, hf, he⟩

theorem allLosers : ∀ x ∈ Joint.remaining 11, Word.GridLoser 11 x :=
  fun _ hx => gridLoser (List.mem_filter.mp hx).1

theorem description_of_grid (hn : Word.NoLong 11) (hr : Word.GridRegion 11)
    (hj : Word.JointExclusion 11) :
    Word.Description (m := 11) (Stationary.points root) :=
  Word.description_of_joint (by decide : 11 ≤ 11) (by decide) hn hr gridWinner hj allLosers

end Erdos1045.Secant.Order22
