module

public import Diameter.Defs
public import Diameter.RegularNegative20
public import Diameter.WordGridRegion
import Diameter.BuildAfterSecantClose98

@[expose] public section

namespace Erdos1045.Secant.Order20

open Stationary.Order20 (root)

theorem gridWinner :
    Word.GridWinner 10 root (priceL 56) (priceK 56) 0.02 0.10 := by
  have ht : (GridAngle.table (2 * 10)).tau = tau := by decide +kernel
  have hd : (GridAngle.table (2 * 10)).delta = delta := by decide +kernel
  unfold Word.GridWinner
  rw [ht, hd]
  exact winner

theorem gridLoser {code : ℕ} (hc : code ∈ losing) : Word.GridLoser 10 code := by
  have ht : (GridAngle.table (2 * 10)).tau = tau := by decide +kernel
  have hd : (GridAngle.table (2 * 10)).delta = delta := by decide +kernel
  unfold Word.GridLoser
  rw [ht, hd]
  obtain ⟨z, hf, he⟩ := trial
  exact ⟨_, _, _, _, _, z, exclusion hc, hf, he⟩

theorem allLosers : ∀ x ∈ (Filters.smallReps 10).tail, Word.GridLoser 10 x :=
  fun _ hx => gridLoser hx

theorem description_of_grid (hn : Word.NoLong 10) (hr : Word.GridRegion 10) :
    Word.Description (m := 10) (Stationary.points root) :=
  Word.description_secant_small (by decide : 8 ≤ 10) (by decide) hn hr gridWinner allLosers

end Erdos1045.Secant.Order20
