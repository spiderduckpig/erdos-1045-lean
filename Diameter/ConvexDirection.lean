module

public import Diameter.ConvexDirectionTest

@[expose] public section

noncomputable section

namespace Erdos1045.Cone

open Real Perimeter
open scoped Fin.NatCast ComplexConjugate

variable {n k : ℕ} [NeZero n] {z : Fin n → ℂ} {H U b p ρ ℓ : ℝ}

theorem arcPhase_eq_conj (i j : Fin n) (hn : 2 ≤ n) (hk : k ∈ layers n) :
    (k * capW n k 1 : ℝ) * displacement (fun a => conj (regular n a)) 1 j /
      displacement (fun a => conj (regular n a)) k i = conj (arcPhase i k j) := by
  rw [← arcPhase_eq i j hn hk]
  simp only [displacement, map_div₀, map_mul, Complex.conj_ofReal, map_sub]

theorem EdgeControl.angle_of_cap (h : EdgeControl z (regular n) U (H/128) ρ ℓ)
    (hn : 3 ≤ n) (hk : k ∈ layers n) (hℓ : 1 ≤ ℓ) (hℓ₁ : ℓ ≤ 1.0004)
    (hb : 0 < b) (hbπ : b < π/2) (hp : 0 < p) (hc : Cap n k H U b p)
    (i : Fin n) : |(ratio z k i).arg| < b := by
  have hk₀ := (mem_layers.mp hk).1
  have hk₁ := (mem_layers.mp hk).2
  have hu : 0 < (k : ℝ)*capW n k 1 := mul_pos (by positivity) (capW_one_pos hk)
  have hq := arcPhase_frame i hn hk
  refine h.angle (L := 0) (by omega) (regular_gap_ne hk i) hu hb.le ?_ ?_
  · rw [direction_eq_sample _ _ _ _ (fun j => arcPhase_eq i j (by omega) hk)]
    exact hq.angleTest hk hℓ hℓ₁ hb hbπ hp hc ρ
  · rw [direction_eq_sample _ _ _ _ (fun j => arcPhase_eq_conj i j (by omega) hk)]
    exact hq.reflect.angleTest hk hℓ hℓ₁ hb hbπ hp hc ρ

/-- The scalar cap implies angular localization from the first-layer budget. -/
theorem angle_of_cap (hn : 128 ≤ n) (hk : k ∈ layers n) (hk2 : 2 ≤ k)
    (hi : Function.Injective z) (hg : Word.Gauge z)
    (hℓ : 1 ≤ OddCase.sideRadius z) (hℓ₁ : OddCase.sideRadius z ≤ 1.0004)
    (hH : edgeAngle z ≤ H) (hU : V z 1 1 ≤ U)
    (hb : 0 < b) (hbπ : b < π/2) (hp : 0 < p) (hc : Cap n k H U b p)
    (i : Fin n) : |(ratio z k i).arg| < b := by
  have h₀ := control (by omega : 2 ≤ n) hi hg
  have hpos : 0 ≤ edgeAngle z := mul_nonneg (Nat.cast_nonneg n) (angular_nonneg z 1)
  have hn' : (128 : ℝ) ≤ n := by exact_mod_cast hn
  have he : edgeAngle z / n ≤ H / 128 :=
    (div_le_div_of_nonneg_right hH (Nat.cast_nonneg n)).trans
      (div_le_div_of_nonneg_left (hpos.trans hH) (by norm_num) hn')
  have hu : EdgeControl z (regular n) U (H/128)
      (‖Spectral.hat (z ∘ (ZMod.finEquiv n).symm) 1‖) (OddCase.sideRadius z) :=
    ⟨h₀.base, h₀.pos, h₀.entropy.trans hU, h₀.deviation.trans he, h₀.length, h₀.mean⟩
  have h3 : 3 ≤ n := by
    have hk' := (mem_layers.mp hk).2
    clear hn
    omega
  exact hu.angle_of_cap h3 hk hℓ hℓ₁ hb hbπ hp hc i

end Erdos1045.Cone

