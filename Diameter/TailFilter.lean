module

public import Diameter.Defs
public import Diameter.TailFilterEnergy

@[expose] public section

noncomputable section

open Finset Erdos1045.Spectral
open scoped Real ComplexConjugate

namespace Erdos1045.Filters

open Tail

theorem center_estimates {m n : ℕ} [NeZero n] {G K v P ξ W D : ℝ}
    (hn : 24 ≤ n) (hm : n = 2*m) (coeff : ∀ i < n, Box.gamma n i ≤ G) (_hg : 0 ≤ G)
    (hk : 1 ≤ K) (hk' : (n:ℝ) ≤ (K-1)*(2*((n:ℝ)-4))) (_hK : K ≤ 1.6)
    (hD : 0 ≤ D) (hD' : K ≤ D^2)
    (hmass : K*G ≤ 1) (hv : 0 ≤ v) (hv' : ∀ i, Box.active n i → 2 ≤ v^2 * Box.gamma n i)
    {f : Fin n → ℝ} (ha : Tail.AntiField f m) (hp : 0 ≤ P) (hp' : P^2 = 2 * ‖Tail.first f‖^2)
    {U : ZMod n → ℂ} (hu : ∀ i, U (i+m) = U i)
    (hr : 0 ≤ ξ) (hr' : ξ^2 = Tail.mean (fun i => (Tail.radial U i)^2))
    (hw : 0 ≤ W) (hw' : W^2 = Spectral.V (edgeReal U)) :
    Spectral.energy (Tail.complete n f) ≤ K * Box.V f + P^2/2 ∧
    (∀ i, |edgeReal (Tail.complete n f) i| ≤ Real.sqrt 2 * P) ∧
    Spectral.energy U ≤ (D*W + 0.708*ξ)^2 ∧
    Frozen.RMS (Tail.transverse (Tail.complete n f + U)) (P + ξ + v*W) := by
  have h₃ : 3 ≤ n := by omega
  have h₆ : 6 ≤ n := by omega
  have hs := complete_self hm h₃ ha
  obtain ⟨X, u, hu'⟩ := exists_split hm h₃ hu
  have hk₀ : 0 ≤ K := zero_le_one.trans hk
  refine ⟨?_, ?_, hu'.total_rate h₆ hm coeff hk hk' hmass hD hD' hr hr' hw hw', ?_⟩
  · have h := hs.mass hm h₆ hk₀ (fun _ hl h' => b_pair_upper hl h' hk hk')
    rw [complete_radial hm h₃ ha] at h
    linarith only [h, hp']
  · have h := hs.first_sup hm h₃ hp
    rw [complete_radial hm h₃ ha] at h
    exact h hp'
  · have hX : Frozen.RMS (J n f) P := ⟨hp, ((J_square h₃ f).trans hp'.symm).le⟩
    have hU := J_rms h₃ (show Frozen.RMS (radial U) ξ from ⟨hr, hr'.ge⟩)
    have hvu : Free u m := ⟨hu'.free, hu'.pure⟩
    have hV := hvu.rms_rate hm h₆ hv hv' hw (hw'.trans hu'.V_total)
    rw [transverse_add, complete_transverse hm h₃ ha, hu'.transverse_eq hm h₃, ← add_assoc]
    exact (hX.add hU).add hV

end Erdos1045.Filters
