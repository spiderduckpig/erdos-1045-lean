module

public import Diameter.FourierTable
public import Diameter.FourierRecurrence

/-!
# Short-prefix spectral inequalities in the finite range
-/

@[expose] public section

noncomputable section

namespace Erdos1045.Spectral

open Perimeter OddCase

variable {n : ℕ} [NeZero n]

theorem spectrum_odd (hn : 13 ≤ n) (hu : n ≤ 256) (ho : Odd n) :
    Spectrum n (shortWeight n (n/4) (fun _ ↦ bridgeC n)) 0 := by
  have hm : n%2 ≠ 0 := by obtain ⟨m,hm⟩ := ho; omega
  simpa only [Grid.prefixW, Grid.margin, Grid.rate, hu, hm, ite_true, ite_false]
    using (Grid.test_sound (by omega : 4 ≤ n) (Grid.test_odd hn hu ho)).1

theorem spectrum_even (hn : 128 ≤ n) (hu : n ≤ 256) (he : Even n) :
    Spectrum n (shortWeight n (n/4) (fun _ ↦ bridgeC n)) (0.14 * (n : ℝ)) := by
  have hm : n%2 = 0 := by obtain ⟨m,hm⟩ := he; omega
  simpa only [Grid.prefixW, Grid.margin, Grid.rate, hu, hm, ite_true]
    using (Grid.test_sound (by omega : 4 ≤ n) (Grid.test_high hn hu)).1

theorem weight_sum_even (hn : 128 ≤ n) (hu : n ≤ 256) (he : Even n) :
    ∑ j ∈ layers n, shortWeight n (n/4) (fun _ ↦ bridgeC n) j < 0.32 * (n : ℝ) := by
  simpa only [Grid.prefixW, Grid.rate, hu, ite_true]
    using (Grid.test_sound (by omega : 4 ≤ n) (Grid.test_high hn hu)).2 he

end Erdos1045.Spectral
