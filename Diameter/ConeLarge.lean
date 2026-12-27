module

public import Diameter.ConeUniform
public import Diameter.ConeTables
public import Diameter.ConvexDirection
public import Diameter.FourierMultiplier
public import Diameter.EvenTrial

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Finset Perimeter

variable {m : ℕ} [NeZero m] {z : Fin (2*m) → ℂ}

theorem optimal_trial (hn : 128 ≤ 2*m) (hz : Optimal z) : 0.224 ≤ logRatio z := by
  rw [trial_ratio hz]
  exact EvenTrial.trial_bridge hn

theorem optimal_budget (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hz : Optimal z) (hg : Word.Gauge z) :
    Budget ((2*m : ℕ) : ℝ) (deficit z) (edgeAngle z) (V z 1 1)
      (totalEntropy z) (angularTotal z) (logRatio z) :=
  budget_of_polygon hn hz.1 hz.injective ho hg (optimal_trial hn hz)

theorem optimal_caps (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hz : Optimal z) (hg : Word.Gauge z) : SupportsCaps z := by
  have h := perimeter_interval hn ho hz.1 hz.injective
    ((by norm_num : (0:ℝ) < 0.224).trans_le (optimal_trial hn hz))
  intro k H U b p hk hk₂
  exact angle_of_cap hn hk hk₂ hz.injective hg h.1 h.2

theorem optimal_initial (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hz : Optimal z) (hg : Word.Gauge z) :
    deficit z < 11 ∧ V z 1 1 < 0.87 ∧ edgeAngle z < 12.25 :=
  (optimal_budget hn ho hz hg).prefix (uniform_bound hn ho hz.1 hz.injective hg)

/-- Localization before any assumption about the matching or the sign word. -/
theorem optimal_localized (hn : 128 ≤ 2*m) (ho : BoundaryOrder z)
    (hz : Optimal z) (hg : Word.Gauge z) :
    Localized (deficit z) (edgeAngle z) (V z 1 1) (totalEntropy z) (angularTotal z) := by
  have hi := hz.injective
  have hc : SupportsCaps z := optimal_caps hn ho hz hg
  have hj := Spectral.cone_projected hn (even_two_mul m) hz.1 hi hg
  apply (optimal_budget hn ho hz hg).localize (uniform_bound hn ho hz.1 hi hg)
  · intro hH hU
    have hs := rough_sectors hn hz.1 hi hc hH hU
    have hh := trade_of_layers (by omega) hi hj hs (by rfl) (rough_transfer hn ho hi)
    convert hh using 1 <;> norm_num
  · intro hH hU
    have hs := fine_sectors hn hz.1 hi hc hH hU
    have hh := trade_of_layers (by omega) hi hj hs (by rfl) (fine_transfer hn ho hi)
    convert hh using 1 <;> norm_num

end Erdos1045.Cone
