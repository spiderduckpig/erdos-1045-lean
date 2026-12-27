module

public import Diameter.FiltersPrices
public import Diameter.IntervalScoresSmall
import Diameter.BuildAfterSecantClose40

@[expose] public section

namespace Erdos1045.Filters

private def fees16 : List Price := [
  ⟨false, 3543⟩, ⟨false, 6547⟩, ⟨false, 4277⟩, ⟨false, 0⟩, ⟨true, 4277⟩,
  ⟨true, 6547⟩, ⟨true, 3543⟩]

private theorem accurate16' : Accurate 8 1000 fees16 :=
  Grid.pricesCheck_sound (by decide) GridModel.gridCheck8 (by decide +kernel)

/-- Direct packed check for the first even order in the finite interval. -/
theorem best16 {s : Fin (2*8) → Bool} (hs : Word.Anti s) :
    Box.score s ≤ Box.score (Word.canonical 8) := by
  obtain ⟨x,hx,rfl⟩ := word_surjective hs
  by_contra! h
  have hh : loss 8 x < ((8 : ℕ) : ℝ) := by
    rw [loss]
    have ht := sub_neg.mpr h
    have hu := mul_neg_of_pos_of_neg (by norm_num : 0 < ((2*8 : ℕ) : ℝ)^2) ht
    exact hu.trans (by norm_num)
  let limit := cost (fees 8 fees16) (balancedCode 8) + 1000*8 + 8^2
  have hc : Covered 8 [balancedCode 8] x :=
    cover_of_cost (k := 20) (limit := limit) (fs := fees 8 fees16)
      (by decide) (by decide +kernel) (by decide +kernel)
      (gap_invariant 8 8) (fun _ _ h => cost_bound accurate16' h) x hx hh
  obtain ⟨r, hr, ho⟩ := hc
  rw [List.mem_singleton] at hr
  subst r
  have he := ho.invariant (by decide) hx (loss_invariant 8)
  rw [loss, loss, word_balancedCode, sub_self, mul_zero] at he
  exact (mul_neg_of_pos_of_neg (by norm_num : 0 < ((2*8 : ℕ) : ℝ)^2) (sub_neg.mpr h)).ne he.symm

end Erdos1045.Filters
