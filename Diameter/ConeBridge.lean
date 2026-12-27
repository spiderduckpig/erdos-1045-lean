module

public import Diameter.ConePrefix
public import Diameter.OddFinite
public import Diameter.FourierFinite
public import Diameter.ProjectionMiddle

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open OddCase

variable {n : ℕ} [NeZero n]

/-- Price and spectral checks for every even order from 128 through 256. -/
theorem certified_low (hn : 128 ≤ n) (hu : n ≤ 256) (he : Even n) : CertifiedPrefix n := by
  obtain ⟨β,p,hp⟩ := (even_prices hn hu he).even he
  refine ⟨fun _ => Spectral.bridgeC n, β, p, ?_, hp, ?_⟩
  · intro j hj
    have he' := Nat.even_iff.mp he
    rw [Spectral.bridgeC, ite_eq_right (by omega : n % 4 ≠ 3)]
    split
    · norm_num
    · rename_i h
      refine ⟨le_rfl, fun _ hd => ?_⟩
      exact (h ⟨Nat.mod_eq_zero_of_dvd hd, hu⟩).elim
  · rw [show 0.28 * (n : ℝ) / 2 = 0.14 * n by ring]
    exact Spectral.spectrum_even hn hu he

/-- The spectral bound at every larger order leaves only the scalar prices. -/
theorem certified_high (hn : 256 ≤ n) (he : Even n) (h : QuarterPrices n 1.5) :
    CertifiedPrefix n := by
  obtain ⟨β,p,hp⟩ := h.even he
  refine ⟨fun _ => 1.5, β, p, ?_, hp, ?_⟩
  · exact fun _ _ => ⟨le_rfl, fun h => (h.not_ge hn).elim⟩
  · rw [show 0.28 * (n : ℝ) / 2 = 0.14 * n by ring]
    exact Projection.Bridge.spectrum_even_mid hn he

theorem certified (hn : 128 ≤ n) (he : Even n) (h : 256 < n → QuarterPrices n 1.5) :
    CertifiedPrefix n := by
  rcases le_or_gt n 256 with hu|hu
  · exact certified_low hn hu he
  · exact certified_high hu.le he (h hu)

end Erdos1045.Cone
